#!/usr/bin/env python3
"""Verify and join the five immutable Paper IV distribution parts."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import tempfile


def fingerprint(path):
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(block)
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, help='Output ZIP path; default: beside this script')
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    manifest = json.loads((base / 'PARTS-MANIFEST.json').read_text())
    filename = manifest['filename']
    if Path(filename).name != filename:
        raise ValueError('Invalid output filename')
    output = args.output if args.output is not None else base / filename
    parts = []
    for record in manifest['parts']:
        name = record['name']
        if Path(name).name != name:
            raise ValueError('Invalid part filename')
        path = base / name
        if path.is_symlink() or not path.is_file():
            raise ValueError('Missing or nonregular part: ' + name)
        if path.stat().st_size != record['bytes'] or fingerprint(path) != record['sha256']:
            raise ValueError('Part checksum mismatch: ' + name)
        parts.append(path)
    if output.exists() or output.is_symlink():
        if (not output.is_symlink() and output.is_file()
                and output.stat().st_size == manifest['bytes']
                and fingerprint(output) == manifest['sha256']):
            print('Already verified: ' + str(output))
            return
        raise FileExistsError('Refusing to replace existing output: ' + str(output))
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(prefix='.paper-iv-', dir=output.parent, delete=False) as stream:
            temporary = Path(stream.name)
            for part in parts:
                with part.open('rb') as source:
                    shutil.copyfileobj(source, stream, 1024 * 1024)
        if temporary.stat().st_size != manifest['bytes'] or fingerprint(temporary) != manifest['sha256']:
            raise ValueError('Reassembled ZIP checksum mismatch')
        os.link(temporary, output)
        print(manifest['sha256'] + '  ' + str(output))
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)


if __name__ == '__main__':
    main()
