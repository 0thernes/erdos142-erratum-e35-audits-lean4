# Claims Registry (`04_Audits_and_Lasserre_Frontier`)

| Claim ID | Statement | Status | Evidence Artifact |
|---|---|---|---|
| `P4-C1` | Erratum E35 all-dimension closure: `muCap3OrbitSF` satisfies `ShearFourierFeasible n D_cap3` for ALL $n \ge 4$ via 8 shifted-Taylor Cholesky+DD certificates (`K = 1`) | Lean proof, with six historical runs across four checker implementations | `E35AllNClosure/E35AllNClosure/AllNClosure.lean`, `VerifyAxioms.lean` |
| `P4-C2` | Unconditional closure of `Lasserre3CapSetLinearBarrier.lean:L23-32` exponential gap ($\forall n \ge 34$ vs $L_3^+$, $\forall n \ge 26$ vs $L_2^{\mathrm{loc}+}$) via Pillar 1 | Derived exact integer arithmetic + Pillar 1 Lean theorem | `audit_results.json`, Pillar 1 `ChernoffBound.lean` |
| `P4-C3` | `c0ldzy17-roth-subquarter` exact SHA-256 source integrity (`b995c774...`, 221 modules, 0 forbidden tokens), `verify.py:L47` `WindowsPath` sort bug, and 3-part $s=1/4$ wall localization | Historical external audit | `scripts/audit_frontier.py`, `audit_results.json`, `FORENSIC_AUDIT_REPORT.md` |
| `P4-C4` | `lab/lasserre_fourier` replay transcript & Atlas SHA pin match; `FINDINGS.tsv:L50` (`B27`) Kıral HTTP 410 retraction conflict | Historical external audit | `scripts/audit_frontier.py`, `audit_results.json` |
| `P4-OPEN` | Erdős Problem #142 asymptotic for $r_k(N)$ | **OPEN** | Not claimed solved. |
