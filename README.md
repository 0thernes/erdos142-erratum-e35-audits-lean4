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

## Headline Deliverables

1. **All-Dimension Machine-Checked Closure of Erratum E35 (`E35AllNClosure`):**
   For every $n\ge4$, Lean proves that the explicit orbit witness satisfies the integer predicate `ShearFourierFeasible` and the normalization $6y_1=D$. The proof uses the shift $u=3^{n-2}-9\ge0$ to prove **positive semidefiniteness** for three quadratic forms on integer vectors. See the [statement and scope](STATEMENT_FIDELITY.md). Strict positive definiteness and the separate upper estimate are outside the theorem.
2. **Unconditional Closure of Conditional Cap-Set Gap (`Lasserre3CapSetLinearBarrier.lean:L23-32`):** Pairing Pillar 1's zero-Mathlib `capset_f3_exponential_bound` (`[propext, Classical.choice, Quot.sound]`) establishes unconditional exponential separation for all $n \ge 34$ ($L_3^+ \ge 3^n/6$) and all $n \ge 26$ ($L_2^{\mathrm{loc}+} \ge 3^{n-1}$).
3. **Forensic Audit of `c0ldzy17-roth-subquarter` (`FORENSIC_AUDIT_REPORT.md`):** Exact cryptographic verification of `proof_inputs_sha256` (`b995c774...`, 221 Lean modules, 0 forbidden tokens), discovery of a cross-platform `WindowsPath` sort bug in `verify.py:L47`, and 3-part structural localization of the $s = 1/4$ wall (`QuarterCap`, `QuarterAllowance`, `PaidEpochRich`/`QuarterInterval`).
4. **Lasserre Fourier Bridge & Tier-0 Hygiene Ledger (`audit_results.json`):** Replayed `lab/lasserre_fourier/replay.py` (exact transcript & SHA-256 match) and logged Kıral HTTP 410 ledger conflict (`FINDINGS.tsv:L50` vs `FRONTIER.md:L1`).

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

**Palomar sandboxed verification (separate Linux `bwrap` run via `PalomarRegistry/PalomarSubmission`):**
- Replays `lake comparator` on `project_path: E35AllNClosure` against zero-import `PalomarChallenge.lean` and records independent acceptance by Lean's kernel, `con-ron --verified`, and `nanoda_bin`.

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
