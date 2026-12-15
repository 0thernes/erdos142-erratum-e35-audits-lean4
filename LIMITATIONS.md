# Limitations (`04_Audits_and_Lasserre_Frontier`)

1. **Concrete witness vs. general predicate implication:** `E35AllNClosure` proves that Link 1's witness `muCap3OrbitSF` satisfies `ShearFourierFeasible n D_cap3` for every $n \ge 4$, closing Erratum E35 for the $[1/6, 47/200 + 99/(200\cdot 3^{n-2})]$ sandwich of $L_3^{\mathrm{SF}}$. Proving a general implication `FeasibleL3PlusF3 → ShearFourierFeasible` for arbitrary moment matrices remains separate.
2. **Standalone verbatim copy:** To stay isolated from concurrent sibling edits inside `01_Canonical_Repos/erdos-142-atlas`, `E35AllNClosure` embeds verbatim copies of `Poly5`, `A6r4..Q2i4`, `S3_int`, `M6_int`, `M2_int`, and `ShearFourierFeasible` directly from `Lasserre3CapSetUpper.lean`.
3. **Local Mathlib replay of `c0ldzy17`:** Our audit verified `c0ldzy17-roth-subquarter`'s cryptographic source hash (`b995c774...`) and zero-forbidden-token hygiene across all 221 modules without recompiling Mathlib `d13f23b7` locally on Windows (`R3.olean = False`).
4. **Read-only hygiene audit:** Tier-0 findings (`B27` Kıral conflict, `state-of-the-frontier` date) are logged cleanly without modifying dirty files in sibling-owned directories.
5. **Publication status:** Unrefereed preprint & audit report; no external DOI minted. Erdős Problem #142 remains open.
