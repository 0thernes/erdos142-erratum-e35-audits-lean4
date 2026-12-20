"""Verify the full E35 audit using the pinned Lake project."""
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    "E35AllNClosure.link1_muCap3_shearFourier_feasible_all_n_ge_4",
    "E35AllNClosure.S3_int_shift_decomp",
    "E35AllNClosure.M6_int_shift_decomp",
    "PalomarChallenge.target_e35_all_n_ge_4",
}
EXPECTED = {"propext", "Classical.choice", "Quot.sound"}


def check(output: str) -> None:
    """Keep the four per-declaration statements in the README reproducible."""
    reports = re.findall(
        r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*$", output, re.MULTILINE
    )
    if len(reports) != len(TARGETS) or {name for name, _ in reports} != TARGETS:
        raise ValueError("Missing, duplicated or unexpected axiom reports")
    for name, axioms in reports:
        if {a.strip() for a in axioms.split(",")} != EXPECTED:
            raise ValueError(f"Unexpected axioms for {name}: {axioms}")


if __name__ == "__main__":
    comparator = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    if set(comparator["permitted_axioms"]) != EXPECTED:
        raise SystemExit("Comparator allowlist differs from the documented axiom set")
    if comparator["theorem_names"] != ["PalomarChallenge.target_e35_all_n_ge_4"]:
        raise SystemExit("Comparator target differs from the audited theorem")
    result = subprocess.run(
        ["lake", "env", "lean", "VerifyAxioms.lean"], cwd=ROOT,
        stdout=subprocess.PIPE, encoding="utf-8",
    )
    print(result.stdout, end="")
    result.check_returncode()
    check(result.stdout)
