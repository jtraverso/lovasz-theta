#!/usr/bin/env python3
"""Rebuild the portable Paper IV formal snapshot with its pinned Lean and Mathlib."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

EXPECTED_LEAN = '4.35.0-rc3'
EXPECTED_MATHLIB = 'c55e6e786f49471c72fbddbec5415808896aec1e'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def sha256(path: Path) -> str:
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default='lake', help='Lake executable for Lean 4.35.0-rc3')
    parser.add_argument('--get-cache', action='store_true', help='Fetch the pinned dependency caches first')
    parser.add_argument('--output-dir', type=Path, help='Verification output directory (default: verification-run/)')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    project = root / 'lean'
    output = (args.output_dir or root / 'verification-run').resolve()
    output.mkdir(parents=True, exist_ok=True)
    lake = Path(shutil.which(args.lake) or args.lake).resolve()
    if not lake.is_file():
        parser.error('Lake was not found; supply --lake with the pinned executable path.')
    env = os.environ.copy()
    env['PATH'] = str(lake.parent) + os.pathsep + env.get('PATH', '')
    stages: list[dict] = []

    def run(stage: str, arguments: list[str]) -> str:
        log_path = output / (stage + '.log')
        command = [str(lake), *arguments]
        started = time.monotonic()
        with log_path.open('w', encoding='utf-8') as log:
            result = subprocess.run(command, cwd=project, env=env, stdout=log, stderr=subprocess.STDOUT)
        stages.append({'stage': stage, 'argv': command, 'exit_code': result.returncode,
                       'seconds': round(time.monotonic() - started, 3), 'log': log_path.name})
        if result.returncode:
            raise RuntimeError(f'{stage} failed with exit {result.returncode}; see {log_path}')
        return log_path.read_text(encoding='utf-8')

    receipt: dict = {'status': 'FAIL', 'stages': stages}
    try:
        manifest = json.loads((root / 'SOURCE-MANIFEST.json').read_text(encoding='utf-8'))
        mismatches = []
        for entry in manifest['files']:
            path = root / entry['path']
            if not path.is_file() or path.stat().st_size != entry['bytes'] or sha256(path) != entry['sha256']:
                mismatches.append(entry['path'])
        if mismatches:
            raise RuntimeError('Source manifest mismatch: ' + ', '.join(mismatches))
        receipt['source_files_verified'] = len(manifest['files'])
        version = run('lean-version', ['env', 'lean', '--version']).strip()
        if f'version {EXPECTED_LEAN},' not in version:
            raise RuntimeError('The selected Lean version does not match the pinned toolchain: ' + version)
        receipt['lean_version'] = version
        if args.get_cache:
            modules = json.loads((root / 'cache-modules.json').read_text(encoding='utf-8'))
            run('dependency-cache', ['exe', 'cache', 'get', *modules])
        run('build', ['build'])
        lock = json.loads((project / 'lake-manifest.json').read_text(encoding='utf-8'))
        pins = []
        for package in lock['packages']:
            if package.get('type') != 'git':
                continue
            repository = project / '.lake' / 'packages' / package['name']
            actual = subprocess.check_output(['git', '-C', str(repository), 'rev-parse', 'HEAD'], text=True).strip()
            if actual != package['rev']:
                raise RuntimeError('Dependency revision mismatch: ' + package['name'])
            pins.append({'name': package['name'], 'revision': actual})
        if not any(p['name'] == 'mathlib' and p['revision'] == EXPECTED_MATHLIB for p in pins):
            raise RuntimeError('Pinned Mathlib revision was not found.')
        receipt['dependency_pins'] = pins
        transcript = run('axiom-audit', ['env', 'lean', '-DwarningAsError=true', 'ReleaseAudit.lean'])
        actual_axioms = {}
        for name, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", transcript, re.S):
            actual_axioms[name] = sorted(x.strip() for x in body.split(',') if x.strip())
        for name in re.findall(r"'([^']+)' does not depend on any axioms", transcript):
            actual_axioms[name] = []
        expected = json.loads((root / 'declaration-manifest.json').read_text(encoding='utf-8'))
        names = {entry['name'] for entry in expected['declarations']}
        if set(actual_axioms) != names:
            raise RuntimeError('The declaration audit did not report exactly the expected names.')
        union = set().union(*(set(v) for v in actual_axioms.values()))
        if not union <= ALLOWED_AXIOMS:
            raise RuntimeError('Unexpected proof axioms: ' + ', '.join(sorted(union - ALLOWED_AXIOMS)))
        for entry in expected['declarations']:
            if actual_axioms[entry['name']] != entry['axioms']:
                raise RuntimeError('Axiom closure changed for ' + entry['name'])
        (output / 'axioms-by-declaration.json').write_text(json.dumps(actual_axioms, indent=2) + '\n', encoding='utf-8')
        receipt.update(status='PASS', audited_declarations=len(names),
                       kind_counts=dict(Counter(d['kind'] for d in expected['declarations'])),
                       layer_counts=dict(Counter(d['layer'] for d in expected['declarations'])),
                       axiom_union=sorted(union), standard_axioms_only=True,
                       native_or_external_kernel_replay=False)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        receipt['error'] = str(error)
    (output / 'verification-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({'status': receipt['status'], 'audited_declarations': receipt.get('audited_declarations'),
                      'receipt': str(output / 'verification-receipt.json'), 'error': receipt.get('error')}))
    return 0 if receipt['status'] == 'PASS' else 1


if __name__ == '__main__':
    raise SystemExit(main())
