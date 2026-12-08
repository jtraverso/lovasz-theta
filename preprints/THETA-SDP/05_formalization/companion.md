# Formal companion — author-review draft 0.1

## Certified source

- Immutable revision: [b59078552224526c06b5d43229495ab8034ca3c4](https://github.com/jtraverso/lovasz-theta/tree/b59078552224526c06b5d43229495ab8034ca3c4).
- [CI PASS](https://github.com/jtraverso/lovasz-theta/actions/runs/48048401286), full library build and 21 distinct axiom queries.
- Lean v4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The full graph of Git dependencies is fixed by lake-manifest.json.
- [Verbatim axiom output](../04_integrity/axiom-audit.txt). All listed theorems use only propext, Classical.choice, Quot.sound.

## Reproduction

```sh
git clone https://github.com/jtraverso/lovasz-theta.git
cd lovasz-theta
git checkout b59078552224526c06b5d43229495ab8034ca3c4
lake exe cache get
lake build ThetaSDP
lake env lean ThetaSDP/Audit.lean
```

## Scope map

| Manuscript result | Source |
|---|---|
| Theorem 1.1, primal attainment | ThetaSDP/GeneralObjective.lean: exists_matrixOpt_maximizer |
| Theorem 1.1, exact dual optimum | ThetaSDP/GeneralObjective.lean: matrixOpt_isLeast_dual, exists_matrix_dual_certificate |
| Theorem 2.1 | ThetaSDP/RobustPSD.lean: robust_diagonal_psd_iff |
| Corollary 2.2 | ThetaSDP/RobustPSD.lean: edge_box_psd_iff (c=1/n) |
| Formula (2.4) | Ordinary spectral consequence of (2.3), explained in the manuscript; not a separate Lean declaration |
| Lemma 3.1 | ThetaSDP/Separation.lean: support_positive_objective; ThetaSDP/GeneralObjective.lean: exists_weighted_edge_support |
| Trace-one characterization of PSD | ThetaSDP/StrongDuality.lean: psd_of_nonneg_on_trace_one |
| Theta specialization | ThetaSDP/GeneralObjective.lean: matrixOpt_allOnes; ThetaSDP/StrongDuality.lean: exists_dual_certificate |

The downstream Mycielski package uses the earlier library-only revision a5cacd79836e585003ecd54e814c4436cb5282cf. Its full mechanical preflight and 76-query audit passed at f0464861030c54f1021b1955b4e84526e2f72be9. The note-specific extension has not itself been submitted to Palomar or checked by independent kernels. No registry ID, DOI or editorial acceptance is claimed.
