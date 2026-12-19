# Editorial inputs

`paper-iv-preprint-1.0.1-en.md` and `paper-iv-preprint-1.0.1-es.md` are byte copies of the published Preprint 1.0.1 manuscripts (tag `paper-iv-v1.0.1`). `scripts/apply_editorial_changes.py` applies the 1.0.2 header changes to them and checks that every mathematical token and all text after the header are unchanged.

`companion-en.md` and `companion-es.md` are the recovered review inputs of the 1.0.1 formal companions, used by `scripts/finalize_companions.py`. The companions are unchanged in 1.0.2.

The final publication files are in `01_manuscript/` and `05_formalization/`; their hashes and public identifiers are bound by the current release gates. The review inputs of the 1.0.1 manuscripts are preserved in the `paper-iv-v1.0.1` tag.
