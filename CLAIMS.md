# Claims Registry (`04_Audits_and_Lasserre_Frontier`)

| Claim ID | Statement | Status | Evidence Artifact |
|---|---|---|---|
| `P4-C1` | Erratum E35 all-dimension closure: `muCap3OrbitSF` satisfies `ShearFourierFeasible n D_cap3` for ALL $n \ge 4$ via 8 shifted-Taylor Cholesky+DD certificates (`K = 1`) | Lean proof, with six historical runs across four checker implementations | `E35AllNClosure/E35AllNClosure/AllNClosure.lean`, `VerifyAxioms.lean` |
| `P4-C2` | Given $3(2.755105)^n$ as the cap-set upper estimate, it lies below $3^n/6$ for $n\ge34$ and $3^{n-1}$ for $n\ge26$. | Derived integer comparison using external inputs | [Arithmetic replay](scripts/check_blocks.py) and [scope](paper/main.tex) |
| `P4-C3` | `c0ldzy17-roth-subquarter` exact SHA-256 source integrity (`b995c774...`, 221 modules, 0 forbidden tokens), `verify.py:L47` `WindowsPath` sort bug, and 3-part $s=1/4$ wall localization | Historical external audit | `scripts/audit_frontier.py`, `audit_results.json`, `FORENSIC_AUDIT_REPORT.md` |
| `P4-C4` | The recorded Fourier replay matched its transcript. The recorded B27 row already marks the withdrawn claim as refuted and retracted. | Historical external audit | [Recorded data](audit_results.json) |
| `P4-OPEN` | Erdős Problem #142 asymptotic for $r_k(N)$ | **OPEN** | Not claimed solved. |
