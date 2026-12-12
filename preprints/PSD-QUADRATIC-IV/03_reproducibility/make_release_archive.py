#!/usr/bin/env python3
"""Build deterministic Paper IV archives and verify a fresh extraction."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
TOP = 'psd-quadratic-paper-iv-v1.0.1'
STAMP = (2026, 12, 12, 12, 0, 0)


def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1048576), b''):
            h.update(chunk)
    return h.hexdigest()


def files_under(root):
    return sorted(p for p in root.rglob('*') if p.is_file() and '__pycache__' not in p.parts)


def archive(root, files, target, top):
    with zipfile.ZipFile(target, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for path in files:
            info = zipfile.ZipInfo(top + '/' + path.relative_to(root).as_posix(), date_time=STAMP)
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, path.read_bytes())


def verify(root):
    run = subprocess.run([sys.executable, str(root / '03_reproducibility/verify_package.py')],
                         cwd=root, text=True, capture_output=True)
    if run.returncode:
        print(run.stdout + run.stderr, file=sys.stderr)
        raise RuntimeError('Package verification failed')
    result = json.loads(run.stdout)
    if result['status'] != 'PASS':
        raise RuntimeError('Package verifier did not return PASS')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    if output == ROOT or ROOT in output.parents:
        raise ValueError('Archive output must be outside the package')
    output.mkdir(parents=True, exist_ok=True)
    source = ROOT / '05_formalization/source'
    source_zip = ROOT / '05_formalization/psd-iv-formal-preprint-1.0.1.zip'
    archive(source, files_under(source), source_zip, 'psd-iv-formal-preprint-1.0.1')
    provenance_path = ROOT / '04_integrity/PROVENANCE.json'
    provenance = json.loads(provenance_path.read_text())
    provenance['formal_archive'] = {'path': source_zip.relative_to(ROOT).as_posix(),
                                   'bytes': source_zip.stat().st_size, 'sha256': sha(source_zip)}
    provenance_path.write_text(json.dumps(provenance, indent=2) + '\n')
    manifest = ROOT / '04_integrity/SHA256SUMS.txt'
    manifest.write_text(''.join(sha(p) + '  ' + p.relative_to(ROOT).as_posix() + '\n'
                                for p in files_under(ROOT) if p != manifest))
    original_result = verify(ROOT)
    paths = files_under(ROOT)
    target = output / (TOP + '.zip')
    archive(ROOT, paths, target, TOP)
    with tempfile.TemporaryDirectory(prefix='paper-iv-101-extraction-') as tmp:
        with zipfile.ZipFile(target) as z:
            if z.testzip() is not None:
                raise RuntimeError('ZIP CRC validation failed')
            expected = {TOP + '/' + p.relative_to(ROOT).as_posix() for p in paths}
            if set(z.namelist()) != expected or len(z.namelist()) != len(expected):
                raise RuntimeError('Archive membership mismatch')
            z.extractall(tmp)
        extracted = Path(tmp) / TOP
        for p in paths:
            if sha(p) != sha(extracted / p.relative_to(ROOT)):
                raise RuntimeError('Archive changed a delivered file')
        if verify(extracted) != original_result:
            raise RuntimeError('Extracted verification differs from the original package')
    digest = sha(target)
    (output / (target.name + '.sha256')).write_text(digest + '  ' + target.name + '\n')
    result = {'status': 'PASS', 'version': '1.0.1', 'archive': target.name,
              'bytes': target.stat().st_size, 'sha256': digest, 'entries': len(paths),
              'byte_exact_fresh_extraction': True, 'verification': original_result,
              'publication_trigger': 'Author-approved merge to main; verified release workflow',
              'source_anchor_commit': provenance['source_anchor_commit']}
    (output / 'paper-iv-preprint-1.0.1-distribution.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
