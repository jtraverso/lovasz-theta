# Paper IV · Preprint 1.0.2

This deposit contains the English and Spanish manuscripts, both formal companions, the complete Lean source archive, and the complete distribution in 5 binary parts. The edition and its frozen files are identical to the official GitHub release.

Preprint 1.0.2 corrects attribution notices in the formal package: four Lean modules adapted from openai/math now carry the upstream authorship and Apache 2.0 notice, and the coverage row of Proposition 3.2 cites the two `BinaryBookPadded` declarations. No mathematical statement, proof or Lean declaration changed. The manuscripts and formal companions are byte-identical to Preprint 1.0.1, so their file names and headers still read 1.0.1. See `RELEASE_NOTES.md` inside the distribution.

The manuscripts and companions can be read directly. The file `psd-iv-formal-preprint-1.0.2.zip` is a standalone formal-source archive. For the full distribution, either download the single ZIP from the [official release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iv-v1.0.2), or reconstruct it from this deposit.

## Reconstruct the full distribution

Save all 5 files ending in `.zip.part001` through `.zip.part005`, `PARTS-MANIFEST.json`, and `reassemble-paper-iv.py` in one directory. Run with Python 3.8 or later:

```sh
python3 reassemble-paper-iv.py
```

The script checks the length and SHA-256 digest of every part and of the resulting archive. It refuses to overwrite an existing file with different contents. The resulting `psd-quadratic-paper-iv-v1.0.2.zip` has 37,514,858 bytes and SHA-256:

```text
b3d99d87dd39428bc039e34911a36d7c9b3a34950ed0a5b3d571bfcf5a407d4c
```

The original `SHA256SUMS` and ZIP checksum sidecar apply to the reconstructed ZIP and the directly supplied release files. `PARTS-MANIFEST.json` supplies the additional transport checksums. Splitting the archive changes no manuscript, proof, audit, or archive byte.

The Lean source anchor of this edition is [`64a6fdd`](https://github.com/jtraverso/lovasz-theta/tree/64a6fdd/preprints/PAPER_IV/05_formalization/source); the release tag `paper-iv-v1.0.2` points to the merge commit `e180108965e4ea78e1346083568c1ca5a0046104`. Full build instructions and the public theorem interfaces are inside the formal archive and the full distribution.
