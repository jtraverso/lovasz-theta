"""Prepare a private WIP checkpoint; never a release/freeze manifest."""
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parent.parent
files = {}
for path in sorted((root / 'lean').rglob('*')):
    if not path.is_file():
        continue
    rel = path.relative_to(root)
    if '.lake' in rel.parts or 'Probe' in path.name or path.name == 'GraphCutTree.lean':
        continue
    if path.suffix not in ['.lean', '.md'] and path.name not in ['LICENSE', 'NOTICE']:
        continue
    files[str(rel)] = path.read_text()
for name in ['lean/lakefile.toml', 'lean/lean-toolchain', 'lean/lake-manifest.json',
             'RUNTIME.md', 'CHECKPOINT.md']:
    path = root / name
    if path.exists():
        files[name] = path.read_text()
for path in sorted(root.glob('*.md')):
    files[path.name] = path.read_text()
for folder in ['audit', 'logs', 'regularization']:
    for path in sorted((root / folder).rglob('*')):
        if not path.is_file() or path.name == 'mathlib-cache.log':
            continue
        if folder == 'logs' and path.suffix == '.json' and not path.name.endswith('-receipt.json'):
            continue  # transient remote search/tree inventories, not proof receipts
        if path.suffix not in ['.json', '.md', '.log', '.lean', '.py', '.txt'] and path.name not in ['LICENSE', 'NOTICE']:
            continue
        files[str(path.relative_to(root))] = path.read_text()
manifest = {
    'status': 'WIP; individual endpoint receipts only; full coverage remains OPEN',
    'sha256': {p: hashlib.sha256(c.encode()).hexdigest() for p, c in files.items()},
}
files['WORKING-SNAPSHOT-MANIFEST.json'] = json.dumps(manifest, indent=2) + '\n'
(root / 'private-snapshot.json').write_text(json.dumps(files))
parts = root / 'snapshot-parts'
parts.mkdir(exist_ok=True)
chunk, size, index = {}, 0, 0
for path, content in files.items():
    if chunk and size + len(content) > 55000:
        (parts / f'{index}.json').write_text(json.dumps(chunk))
        index += 1
        chunk, size = {}, 0
    chunk[path] = content
    size += len(content)
if chunk:
    (parts / f'{index}.json').write_text(json.dumps(chunk))
    index += 1
info = {'files': len(files), 'parts': index,
        'bytes': sum(len(c.encode()) for c in files.values())}
(root / 'snapshot-info.json').write_text(json.dumps(info))
print(json.dumps(info))
