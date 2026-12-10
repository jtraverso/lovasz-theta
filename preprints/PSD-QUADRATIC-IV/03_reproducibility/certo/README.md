# Paper IV: exact certificates for the locality revision

Private review, 2026-12-10. These files support finite algebraic
simplifications of the house, pentagon, and width-two proofs. They do not
change either earlier formal freeze.

## Actual Certo run

`CERTO-RECEIPT.json` records nine successful Certo commands and nine
independent `certo verify --spec ...` replays. All replays returned
`valid complete`. The executable reports **certo 0.40.0, commit df0ec25,
certificate schema 5**. This is the installed `certo-math` CLI previously
used for the Mycielski package; no new toolchain was installed for this run.

Run with any existing compatible installation:

```sh
python3 run_certo.py --certo /path/to/certo
python3 check_algebra_and_boundaries.py
```

The second command is explicitly a supplementary SymPy check, not Certo.
The main receipt records exact commands, source hashes, certificate hashes,
generation output, and replay output. Individual logs and certificates are
in `proofs/`; exact reproducible specifications are in `specs/`.

## Certificate scope

| Certificate | Exact statement checked |
|---|---|
| `house_weighted_sos_identity` | The cleared global house gap is the sum of three nonnegative weighted squares, modulo `h²=2` and `B²=pq(1-p)(1-q)`. The ideal cofactors are `-9(p+q)` and `-2`. |
| `weighted_sos_core` | `2u²+(av)²+(bw)²` is a sum of three squares with rational coefficient data. For the house, use `a=√q`, `b=√p`. |
| `c5_four_edge_corner_margin` | `1-3bc>=1/4` under `b,c>=0`, `b+c<=1`, through the nonsingular substitution `s=b+c`, `delta=b-c` and a certified box polynomial. |
| `c5_four_edge_identity` | `x F = u v + acv + bdu + ad(1-3bc)` from the definitions of `x,u,v,F`. |
| `c5_four_edge_numerator` | The numerator `x F` is nonnegative under the explicitly recorded path-minor slacks and nonnegative factors. |
| `c5_full_support_identity` | The pentagon full-support gap equals a sum-of-squares core plus nonnegative adjacent-budget products. |
| `c5_full_support_half_box` | The full-support gap is nonnegative on the entire closed cube `[0,1/2]^5`, by its 32 exact multiaffine Bernstein coefficients. This strengthens the small-adjacent-sum case; it is supplementary to the manuscript proof. |
| `c5_full_support_sos_core` | `(sum z_i-1)²+sum z_i²` is a global rational sum of squares. |
| `k2m_three_column_corner` | The three-column corner gap is `(1-A)(1-B)+(U-a)b+AV`, under the explicitly recorded budgets and `U>=a`. The other case is symmetric. |

The house identity removes the auxiliary variable `sqrt(pq)`, the
fixed-product comparison, and the symmetric-subfamily maximization.
The pentagon identities replace the four-corner calculation and remove
the two total-mass subcases from the five-edge argument.

## Boundary coverage

For the house, `D=p+q+pq=0` with `p,q>=0` forces `p=q=0`; then `B=0`
and the branch is 3, strictly below `20-12sqrt(2)`. This case is explicit
in the manuscript replacement and the Lean obligations.

For four pentagon edges, `x=1-b-c=0` is not divided away. If `b,c<1`,
the two path-minor slacks force `a=d=0`, so `F=0`. At `(b,c)=(1,0)`,
one has `a=0` and `F=d`; at `(b,c)=(0,1)`, one has `d=0` and `F=a`.
All boundary expressions are nonnegative. The supplementary algebra
receipt verifies their exact substitutions. The full-support split includes
the common boundary `max(z_i+z_(i+1))=1/2` in both valid formulas.

The K2m corner certificate permits equality in either row budget,
zero coordinates, and `U=a`. The remaining rectangle corners reduce to
the existing square criterion, as in the manuscript.

## Mathematical and formal limits

These are exact finite polynomial certificates. They do not certify the
diagonal support lemma, the graph-to-scalar reduction, general PSD block
decomposition, universal-rationality locality, the capacity LP dual, or the
continuous sparsification argument for arbitrary real exponents. Those
arguments have their separate manuscript proofs. Any Lean coverage is
determined by the new addendum's actual compiled declarations and build
receipt, not by these certificates.

`lean-export/` contains exact Certo-generated Lean statements and manifests
for the ideal identities. Export itself is not compilation. The formal
auditor compiles the exported statements and/or their stronger readable
forms against the pinned project and records that result separately.

## Retained exploratory attempt

`attempts/` preserves an initially inconclusive Bernstein search for
`1-3bc` in the original triangular region. Its result was `unknown_solver`,
not a refutation and not a proof. The final certificate uses the exact
sum/difference parameterization. The initial attempt is excluded from
the nine PASS results and remains available for provenance.

## Manuscript replacements

`house-c3-sos-en.md` / `house-c3-sos-es.md` replace Appendix C.3;
`pentagon-d2-en.md` / `pentagon-d2-es.md` replace Appendix D.2.
They retain old cross-reference labels for the editorial remapper.
`BILINGUAL-DELTA.json` confirms that all 78 mathematical fragments agree
literally and that the English/Spanish paragraph boundaries match.
