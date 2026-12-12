# Archive transport and reconstruction

The complete Paper IV distribution and its standalone formal-source ZIP are the public release assets. Each archive is also recoverable from the Git tree: its bytes are split into parts of at most 8 MiB under `distributions/PSD-QUADRATIC-IV/archive-parts/`, outside the preprint package.

The part manifest records the target path, exact size, and SHA-256 of each complete archive and each ordered part. It also records the Git blob identifiers. The materializer accepts only the two expected archive targets, checks the part paths and hashes, verifies the complete byte count and hash, and installs each file atomically without overwriting a conflicting archive.

From the repository root:

```bash
python3 .github/scripts/materialize-paper-iv-archives.py --repo-root .
cd preprints/PSD-QUADRATIC-IV
python3 03_reproducibility/verify_package.py
```

The GitHub workflow reconstructs both archives before package verification and before staging release assets. Asset staging independently checks archive membership and checksums. The public release has eight assets: two manuscript PDFs, two companion PDFs, the complete distribution ZIP, the standalone formal-source ZIP, the distribution checksum sidecar, and `SHA256SUMS`.

This representation addresses the transfer-size limit of the authenticated repository connector. It does not change the frozen Lean source, its source manifest, the formal-source ZIP, or any manuscript or companion PDF. The complete distribution incorporates this transport documentation and the updated reproduction instructions. Its final hash is recorded outside the archive in the distribution receipt, checksum sidecar, part manifest, and reconstruction receipt.

The bounded transport tests cover reconstruction, checksum mismatch, unexpected paths, and existing-file conflicts. The final distribution reconstruction is verified against the actual release assets. The separate GitHub Actions run remains responsible for its fresh Lean compilation; transport tests do not substitute for the formal gates.
