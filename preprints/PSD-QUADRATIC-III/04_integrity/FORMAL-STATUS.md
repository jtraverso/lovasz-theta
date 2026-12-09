# Frozen Lean verification

The [five-file Lean project in this edition](../05_formalization/lean/) is also pinned in the [series repository](https://github.com/jtraverso/lovasz-theta/tree/3574e999c33ea384a369e5a2f5d35ba01a1e25d1/preprints/PSD-QUADRATIC-III/05_formalization/lean). Its original source commit is `93d1d95605082016ca1b760bdb6ece9fcac1351c`. The two modules, the toolchain, and both Lake files match the five Git blobs read back from that commit. Their SHA-256 digests appear in [FROZEN-LEAN-SHA256.txt](FROZEN-LEAN-SHA256.txt). The Linux compiler is Lean 4.35.0-rc3, commit `470d5ce1400764999581fd26d5d72b00d990b0f4`. The Lake manifest pins mathlib at `c55e6e786f49471c72fbddbec5415808896aec1e` and records all dependency revisions.

| Source and scope | Named declarations | Independent replay size |
|---|---:|---:|
| `PaperIII.TriangleScalar`. Interval maximization, the stationary value, the affine triangle determinant and two Gram reconstruction identities | 9 | 6,717 |
| `PaperIII.PrismThreshold`. Weighted quadratic bound and the strict threshold for total loss at most $5/43$ | 2 | 6,450 |
| Joint import of the same two modules | 11 | 6,794 |

The independent replay sizes count the named declarations together with their dependencies. The kernel checked each compiled module from an empty environment. A temporary joint module imports the two source modules and adds no theorem. The kernel and the independent checker `lean4lean` also verified this common environment. The two original source compilations ran with warnings treated as errors. All eleven axiom queries returned exactly `propext`, `Classical.choice`, and `Quot.sound`. The [triangle](axiom-audit-9.txt) and [prism](axiom-audit-2.txt) transcripts give the literal compiler output.

The parameter $h$ in the prism module satisfies $h\ge0$ and $h^2=2$. Its first theorem gives
$$
 ((1+h)a+hb)^2+a^2\le \frac{8126}{945}(a^2+b^2).
$$
The second gives $((1+h)a+hb)^2<1-a^2$ under $a^2+b^2\le5/43$. The proofs use a weighted form of Young's inequality and `nlinarith`. The graph realization, block-tree recursion, bit complexity, geometric reduction and hardness argument are proved in the manuscript.

The two source modules import only mathlib. They declare no new axioms. The axiom transcripts above list the full axiom dependencies of each theorem; none of the eleven uses an external matching or complexity statement. The bibliographic remark on semidefinite lifts in §9 is proved in the manuscript using the separately cited external theorem.

The compiler, kernel, and independent checker ran locally with the pinned environment. The historical hosted job for the original triangle module ended before receiving a runner. Its preserved diagnostic concerns commit `7b897eec1e51b933e173ce137ff1466dac0640d5`. [Evidence and export digests](formal-freeze.json)

## Reproduction

With the pinned Lean release available through Lake, run the following command from the edition root. The script uses a temporary project and writes the new evidence to the chosen output directory. `PAPERIII_LEAN_PACKAGES` optionally selects an absolute path containing the dependency checkouts and their cached build artifacts at the pinned revisions.

```bash
bash 04_integrity/replay-lean.sh /tmp/paper-iii-lean-replay
```

The script builds both modules and their joint import. It verifies the exact theorem and axiom rosters, replays each compiled environment with `leanchecker --fresh`, exports the designated theorem sets, and checks the three exports with `lean4lean`.
