"""Negative tamper test for E35AllNClosure: verify kernel rejects false claims."""
from __future__ import annotations
import os
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOLCHAIN_BIN = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin")
LEAN_LIB = ROOT / ".lake" / "build" / "lib" / "lean"
STD_LIB = TOOLCHAIN_BIN.parent / "lib" / "lean"

env = os.environ.copy()
env["PATH"] = f"{TOOLCHAIN_BIN};{env.get('PATH', '')}"
env["LEAN_PATH"] = f"{LEAN_LIB};{STD_LIB}"

TESTS = [
    ("false_density_above_sixth", """
import E35AllNClosure
theorem bad1 : 5 * E35AllNClosure.muCap3OrbitSF 1 = (E35AllNClosure.D_cap3 : Int) := by decide
"""),
    ("false_pow3_at_1", """
import E35AllNClosure
theorem bad2 : 9 ≤ E35AllNClosure.pow3 1 := by decide
"""),
    ("false_M6_nonzero_deg3", """
import E35AllNClosure
theorem bad3 : E35AllNClosure.M6_shift 3 0 0 ≠ 0 := by decide
"""),
]

def main() -> None:
    with tempfile.TemporaryDirectory() as td:
        for name, code in TESTS:
            f = Path(td) / f"{name}.lean"
            f.write_text(code, encoding="utf-8")
            proc = subprocess.run([str(TOOLCHAIN_BIN / "lean.exe"), str(f)], env=env, capture_output=True, text=True)
            assert proc.returncode != 0, f"TAMPER FAILED: kernel accepted {name}!"
            print(f"[PASS] Kernel rejected false theorem `{name}` (exit {proc.returncode}).")
    print("ALL 3 E35 NEGATIVE TAMPER TESTS PASSED!")

if __name__ == "__main__":
    main()
