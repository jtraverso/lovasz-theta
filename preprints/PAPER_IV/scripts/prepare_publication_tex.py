#!/usr/bin/env python3
"""Build the local XeLaTeX format used by the Linux publication renderer.

Requires an already installed TeX Live/XeTeX distribution. This helper installs
no packages and writes only under the review's temporary directory.
"""
from pathlib import Path
import argparse
import json
import os
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent.parent


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--cache-root', type=Path, default=ROOT/'tmp/pdfs/texmf-var')
    args = parser.parse_args()
    cache = args.cache_root.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    if not shutil.which('xetex') or not shutil.which('kpsewhich'):
        raise SystemExit('An installed TeX Live/XeTeX distribution is required.')
    env = dict(os.environ)
    env.update(TEXMF='{'+str(cache)+',/usr/share/texlive/texmf-dist,/usr/share/texmf}',
               TEXMFVAR=str(cache), TEXMFCONFIG=str(ROOT/'tmp/pdfs/texmf-config'),
               TEXMFCACHE=str(cache), TEXFORMATS=str(cache)+'//:')
    target = cache/'xelatex.fmt'
    if not target.is_file():
        process = subprocess.run(
            ['xetex', '-ini', '-etex', '-jobname=xelatex',
             '-interaction=nonstopmode', '-halt-on-error', 'xelatex.ini'],
            cwd=cache, env=env, text=True, capture_output=True, timeout=120)
        (cache/'format-build.log').write_text(process.stdout+process.stderr)
        if process.returncode or not target.is_file():
            raise SystemExit('Format initialization failed; see '+str(cache/'format-build.log'))
    result = subprocess.run(['kpsewhich', 'xelatex.fmt'], env=env,
                            text=True, capture_output=True, check=True)
    assert Path(result.stdout.strip()).resolve() == target
    print(json.dumps({'status': 'PASS', 'format': str(target)}))


if __name__ == '__main__':
    main()
