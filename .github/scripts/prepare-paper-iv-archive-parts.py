#!/usr/bin/env python3
"""Split the two complete Paper IV release archives into verified Git parts."""
import argparse
import hashlib
import json
from pathlib import Path

TARGETS = (
    'distributions/PSD-QUADRATIC-IV/psd-quadratic-paper-iv-v1.0.1.zip',
    'preprints/PSD-QUADRATIC-IV/05_formalization/psd-iv-formal-preprint-1.0.1.zip',
)
PART_DIR = Path('distributions/PSD-QUADRATIC-IV/archive-parts')
PART_SIZE = 8 * 1024 * 1024


def fingerprints(data):
    return {
        'bytes': len(data),
        'sha256': hashlib.sha256(data).hexdigest(),
        'git_blob_sha': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
    }


def main(root):
    root = root.resolve(strict=True)
    output = root / PART_DIR
    output.mkdir(parents=True, exist_ok=True)
    artifacts = []
    # Read both inputs before writing any transport files.
    inputs = [(name, (root / name).read_bytes()) for name in TARGETS]
    for name, data in inputs:
        if not data:
            raise ValueError('Empty release archive: ' + name)
        item = {'destination': name, **fingerprints(data), 'parts': []}
        expected = set()
        for offset in range(0, len(data), PART_SIZE):
            chunk = data[offset:offset + PART_SIZE]
            filename = Path(name).name + '.part' + str(offset // PART_SIZE + 1).zfill(3)
            destination = output / filename
            temporary = output / (filename + '.tmp')
            temporary.write_bytes(chunk)
            temporary.replace(destination)
            expected.add(filename)
            item['parts'].append({'path': (PART_DIR / filename).as_posix(), **fingerprints(chunk)})
        for old in output.glob(Path(name).name + '.part[0-9][0-9][0-9]'):
            if old.name not in expected:
                old.unlink()
        artifacts.append(item)
    result = {
        'schema': 'paper-iv-archive-parts-v1',
        'artifacts': artifacts,
        'note': 'Transport only. Reassembly preserves the exact frozen release ZIP bytes.',
    }
    temporary = output / 'manifest.json.tmp'
    temporary.write_text(json.dumps(result, indent=2) + '\n')
    temporary.replace(output / 'manifest.json')
    print(json.dumps({'status': 'PREPARED', 'archives': len(artifacts),
                      'parts': sum(len(a['parts']) for a in artifacts),
                      'manifest': (PART_DIR / 'manifest.json').as_posix()}, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo-root', type=Path, required=True)
    main(parser.parse_args().repo_root)
