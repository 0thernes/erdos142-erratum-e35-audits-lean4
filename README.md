# All-Dimension Erratum E35 Closure (`E35AllNClosure`) and Forensic Audits of the Sub-Quarter Roth & Lasserre Frontiers

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, WA, USA
- **Contact:** `0_0@0thernes.art` · `https://0thernes.art` · `https://github.com/0thernes`
- **License:** Apache-2.0 (`Copyright (c) 2026 Alexander Stephen Donahue`)
- **Toolchain:** Lean `4.35.0` (zero Mathlib, zero external dependencies), Python `3.12`
- **Archival Provenance:**
  - Zenodo software + unrefereed preprint archive: Concept DOI [`10.5281/zenodo.25246166`](https://doi.org/10.5281/zenodo.25246166) (v1.0.1 Version DOI [`10.5281/zenodo.25246167`](https://doi.org/10.5281/zenodo.25246167), archiving the GitHub release bundle containing Lean source code, forensic audit scripts, and unrefereed PDF/LaTeX preprint).
  - Software Heritage snapshot: `swh:1:snp:06e19251b052af194b982b797ed694deeebfa9dc`
  - OpenAIRE Research Graph: `od______2659::53cf5c2045174fa33edcf1e3cde0d03d`
- **Epistemic Status:** Unrefereed preprint, forensic audit report, and machine-checked Lean 4 formalization (no peer-reviewed journal DOI). **Erdős Problem #142 remains open.**

## Corrected edition

[Corrected paper](paper/build/main.pdf) · [LaTeX source](paper/main.tex) · [Statement audit](STATEMENT_FIDELITY.md) · [Proof](E35AllNClosure/E35AllNClosure/AllNClosure.lean)

The 20 December revision supersedes the 15 December manuscript on the scope of E35. The PDF and source package in [dist](dist/) are historical artifacts. Their original checksums are preserved. The archival identifiers above describe previous releases. They do not identify the revised paper.

## Results and historical observations

1. **All-Dimension Machine-Checked Closure of Erratum E35 (`E35AllNClosure`):**
   For every $n\ge4$, Lean proves that the explicit orbit witness satisfies the integer predicate `ShearFourierFeasible` and the normalization $6y_1=D$. The proof uses the shift $u=3^{n-2}-9\ge0$ to prove **positive semidefiniteness** for three quadratic forms on integer vectors. See the [statement and scope](STATEMENT_FIDELITY.md). Strict positive definiteness and the separate upper estimate are outside the theorem.
2. **Separate arithmetic comparison.** Given the external cap-set bound $3(2.755105)^n$, it falls below $3^n/6$ from dimension 34 and below $3^{n-1}$ from dimension 26. This comparison assumes the relevant external bounds. The current proof concerns the specific orbit witness.
3. **Historical observations.** The [forensic report](FORENSIC_AUDIT_REPORT.md) records the earlier source-hash and Fourier checks. The [stored ledger](audit_results.json) already labels B27 as refuted and retracted.

## Exact `#print axioms` Audit (`E35AllNClosure/VerifyAxioms.lean`) vs. Comparator Allowlist

- **Comparator allowlist (`E35AllNClosure/comparator.json` `permitted_axioms`):** `["propext", "Classical.choice", "Quot.sound"]`.
- **Exact `#print axioms` output (4 audited declarations; zero `sorryAx`, zero `native_decide`/`ofReduceBool`, zero custom axioms):**
  - `PalomarChallenge.target_e35_all_n_ge_4` (compared `PalomarSolution` target) — `[propext, Classical.choice, Quot.sound]`
  - `E35AllNClosure.link1_muCap3_shearFourier_feasible_all_n_ge_4` — `[propext, Classical.choice, Quot.sound]`
  - `E35AllNClosure.S3_int_shift_decomp` — `[propext, Classical.choice, Quot.sound]`
  - `E35AllNClosure.M6_int_shift_decomp` — `[propext, Classical.choice, Quot.sound]`

## Verification Receipts (`E35AllNClosure`, Local Tool Modes & Separate Palomar Run)

**Local checker suite (6 runs across 4 distinct typechecker implementations):**
- *Lean 4.35.0 C++ kernel (3 runs sharing Lean's kernel implementation):*
  - `lean 4.35.0` (`lake build`): PASS (`0` errors, `0` warnings)
  - `leanchecker --fresh E35AllNClosure`: PASS
  - `leanchecker-paranoid --fresh E35AllNClosure`: PASS
- *Independent external typecheckers (3 distinct implementations):*
  - `con-leche --verified`: PASS (`58,216` declarations)
  - `con-ron --verified`: PASS (`58,216` declarations)
  - `nanoda_bin`: PASS (`59,649` declarations, `0` typechecker errors)
- *Negative tamper controls:* `E35AllNClosure/scripts/tamper_test.py` PASS (three false propositions rejected by the decision tactic).

**Comparator scope.** The challenge and solution are supplied for external comparison. The local commands below do not invoke the Palomar service or establish certificate issuance.

## Independent verification

Run these commands from the repository root with Python 3.12 and elan on PATH. The comparator challenge contains a deliberate placeholder. The audited proof imports the solution.

```sh
cd E35AllNClosure
lake build E35AllNClosure PalomarSolution VerifyAxioms
python -B scripts/check_axioms.py
python -B scripts/tamper_test.py
```

The first script requires all four named declarations with exactly the documented axiom dependencies. The second proves three negations and checks the corresponding failure diagnostics. Missing imports or a failed invocation invalidate the run.

The historical checker totals and forensic observations above concern the original research environment. The optional `verify_six_kernels.py` requires separate checker installations. The historical `scripts/audit_frontier.py` uses additional sibling projects and rewrites the recorded JSON, so run it only on a scratch copy with the original inputs. The two distribution checksums cover the PDF and source archive. They do not authenticate later changes on the main branch.

## Paper replay

Run the following from the repository root with Tectonic and Python 3.12 on PATH. The first command checks the congruence and diagonal dominance of all eight stored integer certificates. The Lean proof separately identifies their matrices with the coefficient arrays.

```sh
python -B scripts/check_blocks.py
tectonic --outdir paper/build paper/main.tex
```

## Verify the complete source tree

From the root of a clean Git checkout run `python -B scripts/check_manifest.py`. The [full manifest](MANIFEST.sha256) covers every tracked file except itself. The check compares both the path list and every file digest. Untracked build products are outside its scope. In an extracted archive without Git, `sha256sum --strict --check MANIFEST.sha256` verifies the listed bytes.

[CHECKSUMS.sha256](CHECKSUMS.sha256) retains the two distribution digests. The complete list additionally covers the Lean sources, proof checks, citation metadata and current paper sources. Text files use LF line endings. To update the list, review the changes, stage new and removed paths, run `python -B scripts/check_manifest.py --write`, inspect the resulting diff and stage the manifest.
