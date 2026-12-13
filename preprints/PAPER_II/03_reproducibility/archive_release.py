"""Build the reproducible Paper II ZIP and its detached SHA-256 checksum."""
import argparse
from pathlib import Path
import hashlib
import subprocess
import sys
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('directory', nargs='?', default=str(root.parent))
args = parser.parse_args()
out = Path(args.directory).resolve()
if out==root or root in out.parents:
    raise ValueError('Choose an output directory outside the package')
out.mkdir(exist_ok=True,parents=True)
verify = [sys.executable, str(root/'03_reproducibility/verify_release.py')]
subprocess.run(verify, check=True)
slug = 'psd-edmonds-paper-ii-v1.0'
target = out/(slug+'.zip')
with ZipFile(target,'w') as archive:
    for p in sorted(q for q in root.rglob('*') if q.is_file()):
        item = ZipInfo(slug+'/'+p.relative_to(root).as_posix(), (2026,12,8,0,0,0))
        item.create_system = 3
        item.external_attr = 0o100644 << 16
        item.compress_type = ZIP_DEFLATED
        archive.writestr(item,p.read_bytes())
with ZipFile(target) as archive:
    assert archive.testzip() is None
digest = hashlib.sha256(target.read_bytes()).hexdigest()
(target.with_suffix('.zip.sha256')).write_text(digest+'  '+target.name+'\n')
print(digest, target.name)
