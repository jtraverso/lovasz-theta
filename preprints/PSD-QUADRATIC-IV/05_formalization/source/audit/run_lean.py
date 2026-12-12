"""Strict incremental Lean checks using the already pinned local dependencies.

This avoids repeating Lake's Git/configuration scans on the remote filesystem.
It does not replace the final aggregate Lake build or semantic coverage audit.
Use a topological order when checking more than one local module.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from build_selected import deps

root = Path(__file__).resolve().parent.parent
project = root / 'lean'
lean = root / 'runtime/lean-4.35.0-rc3-linux/bin/lean'
output_dir = project / '.lake/build/lib/lean'
mathlib_dir = project / '.lake/packages/mathlib/.lake/build/lib/lean'
search = [mathlib_dir, output_dir]
search.extend(p for p in sorted((project / '.lake/packages').glob('*/.lake/build/lib/lean'))
    if p != mathlib_dir)
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join(map(str, search))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

for module in sys.argv[1:]:
    source = project / (module.replace('.', '/') + '.lean')
    if not source.is_file():
        raise SystemExit(f'Missing source: {source}')
    output = output_dir / (module.replace('.', '/') + '.olean')
    output.parent.mkdir(parents=True, exist_ok=True)
    log = root / 'logs' / (module.replace('.', '-') + '-strict-direct.log')
    before = digest(source)
    dependency_paths = {name: output_dir / (name.replace('.', '/') + '.olean')
        for name in deps(module)}
    dependency_hashes = {name: digest(path) for name, path in dependency_paths.items()}
    started = time.monotonic()
    with log.open('w') as stream:
        result = subprocess.run([str(lean), '-j1', '-DwarningAsError=true', '-o',
            str(output), str(source)], cwd=project, env=env,
            stdout=stream, stderr=subprocess.STDOUT)
    stable = before == digest(source)
    dependencies_stable = dependency_hashes == {
        name: digest(path) for name, path in dependency_paths.items()}
    receipt = dict(module=module, source_sha256=before,
        source_unchanged_during_check=stable, exit_code=result.returncode,
        local_dependency_olean_sha256=dependency_hashes,
        local_dependencies_unchanged_during_check=dependencies_stable,
        elapsed_seconds=round(time.monotonic()-started, 3),
        log=str(log.relative_to(root)),
        status='PASS' if result.returncode == 0 and stable and dependencies_stable else 'FAIL')
    if receipt['status'] == 'PASS':
        receipt['olean_sha256'] = digest(output)
    (root/'logs'/(module.replace('.', '-')+'-strict-direct-receipt.json')).write_text(
        json.dumps(receipt, indent=2)+'\n')
    print(json.dumps(receipt), flush=True)
    if receipt['status'] != 'PASS':
        print(log.read_text(), flush=True)
        raise SystemExit(result.returncode or 1)
