# Paper IV · Preprint 1.0.1

This deposit contains the final English and Spanish manuscripts, both formal companions, the complete Lean source archive, and the complete distribution in five binary parts. The mathematical edition and its frozen files are identical to the official GitHub release.

The manuscripts and companions can be read directly. The file `psd-iv-formal-preprint-1.0.1.zip` is a standalone formal-source archive. For the full distribution, either download the single ZIP from the [official release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iv-v1.0.1), or reconstruct it from this deposit.

## Reconstruct the full distribution

Save all five files ending in `.zip.part001` through `.zip.part005`, `PARTS-MANIFEST.json`, and `reassemble-paper-iv.py` in one directory. Run with Python 3.8 or later:

```sh
python3 reassemble-paper-iv.py
```

The script checks the length and SHA-256 digest of every part and of the resulting archive. It refuses to overwrite an existing file with different contents. The resulting `psd-quadratic-paper-iv-v1.0.1.zip` has 37,637,437 bytes and SHA-256:

```text
2d8bbee019a125925e86a2e887376a8cc175e3e57bd2d2576a3a0d6a51b494a5
```

The original `SHA256SUMS` and ZIP checksum sidecar apply to the reconstructed ZIP and the directly supplied release files. `PARTS-MANIFEST.json` supplies the additional transport checksums. Splitting the archive changes no manuscript, proof, audit, or archive byte.

The immutable Lean source anchor is [`6b69e4838e5e7d8d45680404d9a174fc4eefe6a1`](https://github.com/jtraverso/lovasz-theta/tree/6b69e4838e5e7d8d45680404d9a174fc4eefe6a1/preprints/PSD-QUADRATIC-IV/05_formalization/source). Full build instructions and the public theorem interfaces are inside the formal archive and the full distribution.
