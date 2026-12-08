# ThetaSDP — reusable Lovász theta semidefinite library

Author and maintainer: Juan Pablo Traverso Gianini. Apache-2.0 (LICENSE).

This branch is a **library-only distribution** of the independently developed real trace-one SDP, including primal attainment, weak and attained strong duality, quantitative PSD perturbation, and supporting-functional separation. Its ThetaSDP Lean source tree is byte-identical to the certified commit [4c1348a](https://github.com/jtraverso/lovasz-theta/tree/4c1348ac923434e5f783338a85e6f704577c8b0e) ([CI PASS and 13 distinct axiom audits](https://github.com/jtraverso/lovasz-theta/actions/runs/48040045634)). Every audited theorem uses only propext, Classical.choice, Quot.sound.

The historical Shannon-capacity formalization and its Challenge/Solution are preserved in [main](https://github.com/jtraverso/lovasz-theta/tree/main) and the development history. They are deliberately excluded from this distribution to avoid top-level module shadowing in downstream Palomar submissions. No theorem source is altered.

Lean v4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The manifest pins the complete dependency graph. Use the package from its repository root, with no subDir.

Build: `lake exe cache get`, `lake build`, `lake env lean ThetaSDP/Audit.lean`.

See SDP_CHECKPOINT.md for the proof architecture, prior provenance and certified source revision. The original Mycielski preprint used Jinshan Mu's LovaszTheta library; this library is independently implemented over Mathlib, without copying that source. Packaging-only changes require fresh CI verification.
