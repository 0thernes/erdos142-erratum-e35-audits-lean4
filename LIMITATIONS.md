# Limitations (`04_Audits_and_Lasserre_Frontier`)

1. **Witness scope.** The Lean theorem proves feasibility of one explicit integer witness at every $n\ge4$. An upper bound requires a separate theorem and comparison of definitions. The proof gives no general implication between the two feasibility predicates.
2. **Standalone verbatim copy:** To stay isolated from concurrent sibling edits inside `01_Canonical_Repos/erdos-142-atlas`, `E35AllNClosure` embeds verbatim copies of `Poly5`, `A6r4..Q2i4`, `S3_int`, `M6_int`, `M2_int`, and `ShearFourierFeasible` directly from `Lasserre3CapSetUpper.lean`.
3. **Local Mathlib replay of `c0ldzy17`:** Our audit verified `c0ldzy17-roth-subquarter`'s cryptographic source hash (`b995c774...`) and zero-forbidden-token hygiene across all 221 modules without recompiling Mathlib `d13f23b7` locally on Windows (`R3.olean = False`).
4. **Read-only hygiene audit:** Tier-0 findings (`B27` Kıral conflict, `state-of-the-frontier` date) are logged cleanly without modifying dirty files in sibling-owned directories.
5. **Publication status:** Unrefereed preprint and audit archive (Zenodo Concept DOI `10.5281/zenodo.25246166`, v1.0.1 Version DOI `10.5281/zenodo.25246167`; no peer-reviewed journal DOI). Erdős Problem #142 remains open.
