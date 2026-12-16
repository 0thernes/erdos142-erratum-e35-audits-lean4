# Pillar 4 — Forensic Audits, Erratum E35 All-Dimension Lean 4 Closure, and Frontier Gap Decomposition

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, WA, USA
- **Date:** December 15, 2026
- **License:** Apache-2.0 (`Copyright (c) 2026 Alexander Stephen Donahue`)
- **Structured Data:** [`audit_results.json`](audit_results.json)
- **Standalone Lean 4 Package:** [`E35AllNClosure/`](E35AllNClosure/)

---

## 1. Machine-Checked All-Dimension Closure of Erratum E35 (`R127` / Paper 21)

### Background (Prior Open Erratum)
Both `erdos-142-state-of-the-frontier/ERRATA.md:L17` (`R127`) and `erdos-142-atlas/lean/Lasserre3CapSetUpper.lean:L24-27` recorded **Erratum E35**:
> The lower point `muCap3` ($\ge 3^n/6$, for `FeasibleL3PlusF3`) and the upper bound $47/200 + 99/(200\cdot 3^{n-2})$ (for `ShearFourierFeasible`, $n \ge 4$) were linked only at $n = 4$ (`link1_muCap3_shearFourier_feasible_n4`); compatibility for $n \ge 5$ was unformalized.

### Resolution (Zero-Mathlib Lean 4.35.0, All $n \ge 4$)
Writing $q := 3^{n-2} = 9 + u$ with $u = 3^{n-2} - 9 \ge 0$ for every $n \ge 4$, we expand the exact polynomial realified moment blocks `S3_int (9 + u) muCap3OrbitSF` (degree 3 in $u$, $3 \times 3$) and `M6_int (9 + u) muCap3OrbitSF` (degree 2 in $u$, $12 \times 12$) around $q = 9$:
$$S_3(9+u) = S_{3,0} + u S_{3,1} + u^2 S_{3,2} + u^3 S_{3,3}, \qquad M_6(9+u) = M_{6,0} + u M_{6,1} + u^2 M_{6,2}.$$
Exact rational $LDL^T$ factorization reveals that **all seven shifted Taylor coefficient matrices and the $n$-independent $4 \times 4$ block $M_2$ are simultaneously strictly positive definite**, each certified at scaling $K = 1$ with huge diagonal-dominance margins:

| Block | Dim | GCD Factor | Scaling Vector `sc` | Min DD Margin (`K = 1`) |
|---|---:|---:|---|---:|
| `S3_0` ($u^0$) | $3\times 3$ | `960` | `[1, 6, 64]` | `6,852,875,216` |
| `S3_1` ($u^1$) | $3\times 3$ | `108` | `[1, 6, 65]` | `14,732,385,574` |
| `S3_2` ($u^2$) | $3\times 3$ | `486` | `[1, 6, 67]` | `240,023,941` |
| `S3_3` ($u^3$) | $3\times 3$ | `8748` | `[1, 6, 69]` | `165,546` |
| `M6_0` ($u^0$) | $12\times 12$ | `72` | `[1,6,4,6,4,5,2,10,7,10,7,9]` | `34,075,648` |
| `M6_1` ($u^1$) | $12\times 12$ | `12` | `[1,6,5,6,5,6,2,10,8,10,8,10]` | `24,681,377` |
| `M6_2` ($u^2$) | $12\times 12$ | `36` | `[1,5,5,5,5,6,2,9,9,9,9,10]` | `3,571` |
| `M2` ($n$-indep.) | $4\times 4$ | `12` | `[1, 1, 2, 2]` | `644,755` |

In [`E35AllNClosure/E35AllNClosure/AllNClosure.lean`](E35AllNClosure/E35AllNClosure/AllNClosure.lean), we machine-check `link1_muCap3_shearFourier_feasible_all_n_ge_4`:
$$\forall n \ge 4,\quad \mathrm{ShearFourierFeasible}\; n\; D_{\mathrm{cap3}}\; \mathrm{muCap3OrbitSF} \;\land\; 6 \cdot \mathrm{muCap3OrbitSF}(1) = D_{\mathrm{cap3}}.$$
This upgrades Paper~21's bounds into a genuine all-$n \ge 4$ two-sided sandwich of the single Degree-6 relaxation $L_3^{\mathrm{SF}}(H_3(\mathbb{F}_3^n))$:
$$\frac{1}{6}\cdot 3^n \;\le\; L_3^{\mathrm{SF}}\!\bigl(H_3(\mathbb{F}_3^n)\bigr) \;\le\; \left(\frac{47}{200} + \frac{99}{200\cdot 3^{n-2}}\right) 3^n \;\le\; \frac{29}{100}\cdot 3^n \qquad (\forall\, n \ge 4).$$

*Honest Boundary:* This proves that the specific lower witness `muCap3OrbitSF` satisfies `ShearFourierFeasible` for all $n \ge 4$; proving a universal implication `FeasibleL3PlusF3 → ShearFourierFeasible` for arbitrary (non-symmetric) moment vectors remains a separate formalization task.

---

## 2. Unconditional Closure of the Conditional Ellenberg–Gijswijt Gap (`Lasserre3CapSetLinearBarrier.lean:L23-32`)

`erdos-142-atlas/lean/Lasserre3CapSetLinearBarrier.lean:L23-32` explicitly flags that the exponential separation between $L_3^+(H_3(\mathbb{F}_3^n)) \ge 3^n/6$ and $r_3(\mathbb{F}_3^n)$ was conditional on (a) an unformalized Ellenberg–Gijswijt theorem and (b) finite-$n$ numeric checks ($10 \le n \le 499$). Pillar~1's zero-Mathlib theorem `EllenbergGijswijt.capset_f3_exponential_bound` (`[propext, Classical.choice, Quot.sound]`, `|A|^3 * 1000000^(3n) ≤ 27 * 2755105^(3n)` for all $n \in \mathbb{N}$) removes both conditions completely:
- Against $L_3^+(H_3(\mathbb{F}_3^n)) \ge 3^n/6$: $18 \cdot 2755105^n < 3000000^n$ holds for **every $n \ge 34$**.
- Against $L_2^{\mathrm{loc}+}(H_3(\mathbb{F}_3^n)) \ge 3^{n-1}$: $9 \cdot 2755105^n < 3000000^n$ holds for **every $n \ge 26$**.

---

## 3. Forensic Audit of `c0ldzy17-roth-subquarter` & Exact 3-Part Structural Proof of the $s = 1/4$ Wall

Audited repository: `L:\Erdos 142\01_Canonical_Repos\external-references\c0ldzy17-roth-subquarter` (commit `cc026e0`).

1. **Cryptographic Source Integrity (`VERIFIED`):** Recomputing `proof_inputs_sha256` across all `221` `.lean` modules under `R3/` + `R3.lean` + 5 verifier/manifest files using POSIX `Path.parts` ordering reproduces `VERIFICATION.json`'s recorded digest **`b995c774e93a7810a64ee0b0bcc2ee7c108e0ec034bd6485fd88eb0d8b30bc89` bit-for-bit (`EXACT MATCH`)**. Static scan finds **`0` forbidden tokens** (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `@[extern`, `implemented_by`) across all `221` source files.
2. **Local Replay Status (Honest Reporting):** `.lake/build/lib/lean/R3.olean` and `Mathlib.olean` are `False` (not compiled locally on this Windows host; the recorded receipt ran on macOS arm64 Lean `4.34.1`, `3,139` declarations, Mathlib `d13f23b7`).
3. **Cross-Platform Verifier Bug Discovered (`class: bug`):** `verify.py:L47` runs `for path in sorted(inputs):` directly on `pathlib.Path` objects. On Windows (`WindowsPath` case-insensitive ordering), `proof_digest()` computes `e53d312889050da77e2ffe8cf1c8c4d11664049422349d365afc1f785e5bf8ac` instead of macOS/Linux's `b995c774...`, causing false verification mismatches across OSes. Fix: `sorted(inputs, key=lambda p: p.relative_to(ROOT).parts)`.
4. **Exact Scope & Structural Anatomy of the $s = 1/4$ Quarter-Power Wall (`class: gap`):**
   - `R3.CheckedQuarter.all_subquarter` proves `AllSubquarterBounds` ($\forall s < 1/4$, `FixedPowerUpper s`) and `sets_subquarter` proves the matching individual-set bound. It does **not** prove `ConstantQuarterBound` ($s = 1/4$) nor `ManuscriptBound` ($(\log n)^{1/4} \exp(-C(\log\log n)^{2/3})$).
   - **Exact 3-part wall mechanism:**
     1. `R3/QuarterCap.lean:L8-9`: finite restart loop of length $M = \lceil 1/\delta \rceil = \lceil 20/\varepsilon \rceil$, decaying the log-peak cap by $L^{-\delta}$ per restart.
     2. `R3/QuarterAllowance.lean:L10-49`: geometric Bohr rank allowance `allowance c a0 M L i = 128 * L^2 * (C(c, a0, M) * L^{slope c})^i`, absorbing `128 * C^{M+1}` into $L^{\varepsilon/40}$ and requiring $(M+1)\cdot\mathrm{slope}(c) \le \varepsilon/40$, where `C(c, M)` explodes super-exponentially in $M = 20/\varepsilon$.
     3. `R3/PaidEpochRich.lean:L24-48` & `R3/QuarterInterval.lean:L44-59`: integrating per-unit density-gain fee $C_\varepsilon L^{2+\varepsilon} h$ yields total rank $R \le C'_\varepsilon L^{3+\varepsilon}$ and $\log N \le C_\eta L^{4+\eta}$, blocking $s = 1/4$ until BOTH the per-restart $L^\theta$ slope blowup and the $M$-dependent constant `C(c, M)` are eliminated uniformly.

---

## 4. Lasserre Fourier Bridge Audit (`erdos-142-atlas/lab/lasserre_fourier`)

- **Live Replay:** `python -B replay.py` exited `0` and matched `check_fourier.txt` byte-for-byte (`r = 3, N = 6, mod 13` 36-minor check); `lean/LasserreUniversalBarrier.lean` SHA-256 (`cc5d3da08b6fb2ec380e3b9ce7c5d72c39c95acd4e057f977afc8891dfb3dc5b`) matched the pinned hash in `replay.py:L13`.
- **Exact Formalization Gap (`class: gap`):** The 5 Lean modules (`Crossing.lean`, `Overlap.lean`, `Frequency.lean`, `SliceParseval.lean`, `Absorption.lean`) verify `LasserreMask.Expansion` conditionally; the uniform-in-$N$ theorem remains honestly marked `paper-only`, awaiting formalization of the random trigonometric profile, degree-$t$ Fourier coefficient extraction, and signed-list cancellation uniformly across all $N$.

---

## 5. Tier-0 Audit Ledger (Build Standard v1.2.0 10-Class Taxonomy — Read-Only)

| ID | Class | Target File / Scope | Exact Verified Finding | Recommended Action |
|---|---|---|---|---|
| `A4-01` | `gap` *(CLOSED HERE)* | `Lasserre3CapSetUpper.lean` / `ERRATA.md:L17` (E35 / R127) | `muCap3` vs `ShearFourierFeasible` linked only at $n = 4$ | **Closed for ALL $n \ge 4$** via `E35AllNClosure.link1_muCap3_shearFourier_feasible_all_n_ge_4` (verified by Lean 4.35.0 plus external checkers `con-leche`, `con-ron`, `nanoda_bin`). |
| `A4-02` | `gap` *(CLOSED HERE)* | `Lasserre3CapSetLinearBarrier.lean:L23-32` | Exponential cap-set gap conditional on unformalized EG + finite-$n$ numerics | **Closed unconditionally** by Pillar~1 (`capset_f3_exponential_bound`) for all $n \ge 34$ ($L_3^+$) and $n \ge 26$ ($L_2^{\mathrm{loc}+}$). |
| `A4-03` | `bug` | `c0ldzy17-roth-subquarter/verify.py:L47` | `sorted(inputs)` depends on OS `Path` comparator (`WindowsPath` produces `e53d3128...` vs POSIX `b995c774...`) | Sort by `p.relative_to(ROOT).parts` in upstream verifier. |
| `A4-04` | `gap` | `c0ldzy17-roth-subquarter/R3/Quarter{Cap,Allowance,Interval}.lean` | Proves $s < 1/4$ only; $M = 20/\varepsilon$ geometric allowance blocks $s = 1/4$ and `ManuscriptBound` | Eliminate $M$-dependent super-exponential factor `C(c, M)` and per-restart $L^\theta$ slope. |
| `A4-05` | `gap` | `erdos-142-atlas/lab/lasserre_fourier/` | Conditional 5-module Lean proof; uniform all-$N$ bridge remains paper-only | Formalize trigonometric profile & degree-$t$ Fourier extraction uniformly in $N$. |
| `A4-06` | `conflict` | `erdos-142-atlas/FINDINGS.tsv:L50` vs `FRONTIER.md:L1` | `FRONTIER.md:L1` records Kıral (`10.5281/zenodo.24643030`) HTTP 410 retraction, while `FINDINGS.tsv:L50` (`B27`) still says `open \| unverified` | Mark `B27` retracted / HTTP 410 in next non-conflicting Atlas hygiene pass. |
| `A4-07` | `issue` | `erdos-142-state-of-the-frontier/README.md:L9` | Edition `1.3.0` dated `12 December 2026` predates E35 all-$n$ closure, Pillar 1 EG, Pillar 2 primorial-collapse + $\beta_{10}(7)=29/35$, and Pillar 3 spec/oscillation theorems | Roll forward in next Edition 1.4.0 release after sibling sessions merge. |
