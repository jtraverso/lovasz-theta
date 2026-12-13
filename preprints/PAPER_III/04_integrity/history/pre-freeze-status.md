# Historical record of the triangle module before the freeze

This record preserves the diagnostic for an earlier revision. The [final verification record](../FORMAL-STATUS.md) and [axiom transcript](../axiom-audit-9.txt) give the results for the frozen source.

The candidate Lean source is pinned to private commit 4384b7e2b0852e552af7929a1363debde875dde3 of jtraverso/combinatorics-graph-theory-papers. Its Git blob is 02f07ee51fed0f170ad72f18f1904ac68e3fb320. The four files in the lean directory match their blobs at that commit.

[Archived output from the previous compiler run](previous-ci-excerpt.txt) at c229fc18184d06ec7841fe42d0423f977c17ec3f printed [propext, Classical.choice, Quot.sound] for the first eight declarations in namespace PSDPowered. The final proof, reconstructed_det_zero, failed before cancellation of s². Its previous output includes sorryAx. The text of the first eight declarations, including all definitions they use, is identical in both commits. The archived extract reproduces the diagnostic and axiom lines verbatim, with timestamps.

In the corrected source, the radicand is rewritten to s² so that the factor canceled in the final step remains s². GitHub reported failure before assigning a runner on both attempts of [the corrected run](corrected-ci.json). The attached metadata records zero milliseconds for both jobs and an empty list of steps. A successful compiler run and nine fresh axiom lines are required for the formal freeze.

The scalar file uses nlinarith for sign comparisons and the objective reconstruction, ring for polynomial identities, and field_simp for nonzero denominators. The Lean toolchain is v4.35.0-rc3. lake-manifest.json pins the dependencies. The CERTO directory supplies independent checks of the cleared reconstruction identity and other local formulas.

To replay with the pinned environment, run from the lean directory:

```sh
lake exe cache get
lake env lean PaperIII/TriangleScalar.lean
```

The workflow records the full compiler output and checks that every declared axiom belongs to the allowlist.
