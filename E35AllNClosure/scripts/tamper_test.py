"""Require three true controls and three specific Lean decision failures."""
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLAIMS = (
    "5 * E35AllNClosure.muCap3OrbitSF 1 = (E35AllNClosure.D_cap3 : Int)",
    "9 ≤ E35AllNClosure.pow3 1",
    "E35AllNClosure.M6_shift 3 0 0 ≠ 0",
)


def compile_examples(directory: Path, negate: bool) -> subprocess.CompletedProcess:
    path = directory / ("Positive.lean" if negate else "Negative.lean")
    lines = ["import E35AllNClosure"]
    for prop in CLAIMS:
        statement = f"¬ ({prop})" if negate else prop
        lines.append(f"example : {statement} := by decide")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return subprocess.run(
        ["lake", "env", "lean", str(path)], cwd=ROOT,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8",
    )


def check_negative(code: int, output: str) -> None:
    # Missing imports, broken tools and unrelated errors cannot count as evidence.
    errors = re.findall(r"Negative\.lean:(\d+):\d+: error: (.*)", output)
    if (code != 1 or output.count("error:") != len(CLAIMS)
            or sorted(int(n) for n, _ in errors) != list(range(2, 2 + len(CLAIMS)))
            or any(msg != "Tactic `decide` proved that the proposition" for _, msg in errors)
            or output.count("is false") != len(CLAIMS)):
        raise RuntimeError(f"Expected one false decision per test, got exit {code}\n{output}")


def main() -> None:
    with tempfile.TemporaryDirectory() as td:
        positive = compile_examples(Path(td), True)
        if positive.returncode:
            raise RuntimeError(f"Could not prove the three negations\n{positive.stdout}")
        negative = compile_examples(Path(td), False)
        check_negative(negative.returncode, negative.stdout)
    print("Lean proved all three negations and rejected the three false claims by decide.")


if __name__ == "__main__":
    main()
