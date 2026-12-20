"""Cross-check all eight integer tables and the separate crossover arithmetic."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "E35AllNClosure/E35AllNClosure/AllNClosure.lean"
BLOCKS = {
    "S3_0": (3, 960), "S3_1": (3, 108), "S3_2": (3, 486), "S3_3": (3, 8748),
    "M6_0": (12, 72), "M6_1": (12, 12), "M6_2": (12, 36), "M2": (4, 12),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def entries(line, d, default):
    a = [default] * d
    seen = set()
    for col, x in re.findall(r"\|\s*(\d+)\s*=>\s*(-?\d+)", line):
        j = int(col)
        require(j < d and j not in seen, "column index differs from table shape")
        seen.add(j)
        a[j] = int(x)
    require(line.strip().endswith(f"| _ => {default}"), "unexpected default")
    return a


def matrix(text, name, d):
    section = text.split("private def " + name + " ", 1)[1].split("\nprivate ", 1)[0]
    rows = re.findall(r"^\s*\| (\d+) => match j with (.+)$", section, re.MULTILINE)
    require([int(i) for i, _ in rows] == list(range(d)), f"row indices for {name}")
    return [entries(s, d, 0) for _, s in rows]


def check(text, name, d, factor):
    header = f"verifyScaledCholeskyDD {d} {factor} 1 {name}_sc "
    require(text.count(header) == 1, f"certificate parameters for {name}")
    line = text.split(f"private def {name}_sc ", 1)[1].splitlines()[0]
    scale = entries(line, d, 1)
    require(min(scale) > 0, f"nonpositive scale for {name}")
    c, u, delta = [matrix(text, name + suffix, d) for suffix in ("_Ms", "_U", "_Del")]
    margins = []
    for i in range(d):
        for j in range(d):
            gram = sum(row[i] * row[j] for row in u)
            require(delta[i][j] == delta[j][i], f"symmetry {name}[{i},{j}]")
            require(scale[i] * scale[j] * c[i][j] == gram + delta[i][j],
                    f"decomposition {name}[{i},{j}]")
        margins.append(delta[i][i] - sum(abs(delta[i][j]) for j in range(d) if i != j))
    require(min(margins) >= 0, f"negative residual margin for {name}")
    return scale, min(margins)


def main():
    text = LEAN.read_text(encoding="utf-8")
    report = (ROOT / "FORENSIC_AUDIT_REPORT.md").read_text(encoding="utf-8")
    for name, (d, factor) in BLOCKS.items():
        scale, margin = check(text, name, d, factor)
        line, = (s for s in report.splitlines() if s.startswith("| " + chr(96) + name + chr(96)))
        g, sc, value = re.findall(r"\x60([^\x60]+)\x60", line)[-3:]
        require(int(g) == factor and sc.replace(" ", "") == str(scale).replace(" ", ""),
                f"report scale or divisor for {name}")
        require(value == f"{margin:,}", f"report margin for {name}, expected {margin:,}")
        print(f"{name}: {d*d} entries, minimum residual margin {margin:,}")
    for a, n in [(18, 34), (9, 26)]:
        for k in (n - 1, n):
            require((a * 2755105**k < 3000000**k) == (k == n), f"crossover {a}, n={k}")
        print(f"factor {a}: first strict crossover at n={n}")


if __name__ == "__main__":
    main()
