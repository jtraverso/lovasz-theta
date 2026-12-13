# Paper IV — Preprint 1.0.1

Edition date: December 12, 2026. Previous public edition: Preprint 1.0.

## Mathematical and formal changes

This edition supplies the completed graph-level formalization: recursive extraction from an arbitrary supported PSD matrix, rationality and retention locality for the canonical blocks, signed rational optimization, and the instantiated polynomial binary Turing-machine optimizer. The selected manuscript interface contains 625 declarations (541 theorems and 84 definitions), preserving the 606 interfaces of the completed formal-closure baseline and adding 19 optimization interfaces.

The denominator argument now counts auxiliary book values by C_B = 4(1 + ell_B + choose(ell_B,2)), with 2 C_B = e_B^2 + 7. Consequently 2 T(G) <= m^2 + 9m, and the common denominator satisfies D <= 2^(32(L+1)(m^2+9m)). The same denominator controls the actual dynamic-programming messages and the returned optimal value. Bounded book size gives T(G) <= m + 4km. These sharpen denominator estimates; the established polynomial running-time theorem continues to use its valid conservative numerator and operand bounds.

Theorem 3.4 explains the masked-weight identity for selected induced subgraphs and identifies the formal endpoint behind the explicit oracle constant 64. The optimizer transports rational squared coordinates and a block assignment; its correctness theorem supplies the real PSD realization.

Appendix D.1 includes the direct capacitated-flow reduction and doubled-cut rounding. The finite criteria produce one law satisfying every Poisson test. The full formal correspondence also covers the exact local curves, arithmetic classification, examples, appendices, and conditional structural assertions in Section 7.

## Editorial and reference changes

The English and Spanish manuscripts incorporate the final Section 6 wording, remove the private-review header, and use an absolute immutable public URL for the formal companion. The bibliographic entry for Poisson I identifies its already public v1.0 release and PDF. The final DOI identifiers are included in the manuscript header and the Poisson reference; the internal publication record tracks their registration separately.

The checked thin spaces in Lemma 2.6, Lemma 3.1, Theorems 4.3 and 4.7, Appendix C, and Appendix D.1 are preserved. The bibliography and unnumbered raw-versus-convexified retention remark retain the agreed series style.

## Verification and distribution

The package provides separate records for all-source compilation, selected interfaces, semantic correspondence, the complete kernel declaration census, and public import clients. Only `propext`, `Classical.choice`, and `Quot.sound` occur in the audited axiom union. Exact certificates and bilingual mathematical parity are replayed independently.

The source manifest, package checksums, standalone formal archive, and full distribution bind the delivered bytes. A clean reproduction helper builds in a new directory with the pinned toolchain and dependency commits. The original 1.0 tag and distribution are preserved.
