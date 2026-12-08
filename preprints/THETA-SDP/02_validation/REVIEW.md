# Draft validation and provenance

Status: author-review draft 0.1; not a released preprint. The code freeze is b59078552224526c06b5d43229495ab8034ca3c4; CI run 48048401286 is PASS. No DOI reserved and no submission made.

## Editorial template

The two preambles are byte-for-byte copies of the author's published Poisson preprint series templates, themselves adapted from Erdős Paper IV v1.23. Source blobs: English d955f0ee6041ce4324c08db91a9ca3a071ac465b, Spanish 9b0093ba12c4b80233bae0c2a91c8ea906da02af. The author header, numbering, style of proof exposition, acknowledgments, and explicit AI disclosure follow the published Mycielski and Poisson manuscripts. No tools not used in this project are credited. The current source is bilingual Markdown; build_note.py renders using Pandoc and XeLaTeX.

## Literature and novelty gate

- Lovász (1979): theta function and classical graph parameter.
- Boyd–Vandenberghe (2004), Sections 5.2–5.3: Slater and the geometric interpretation of duality.
- Rendl (2010), Chapter 18: trace-one primal–dual theta and strict feasibility of the scaled identity.
- Rohn (1994), DOI 10.1137/S0895479891219216: interval-matrix definiteness/semidefiniteness criteria. The note does not claim mathematical priority for the diagonal-center specialization.
- Jinshan Mu's pinned library: approximate dual certificates followed by a compact subsequence; compare the proof in Lean/LovaszTheta/Duality.lean at 37019ecfa2c34ce22c8a9fe9f54e97efb01c71df. Credit is preserved. No source from that repository was copied.

## Review still required

Author mathematical and stylistic review; further bibliography search for existing independent Lean formalizations before a priority claim; editorial and PDF rendering audit; final version/release and DOI decisions. The spectral-radius reformulation is stated as an ordinary consequence, not as a separately kernel-audited theorem. This draft does not claim that all mathematical results are novel or that Palomar has registered the new note.
