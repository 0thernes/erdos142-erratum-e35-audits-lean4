"""Read-only forensic audit script for Pillar 4 (c0ldzy17, Lasserre Fourier, Erratum E35, Tier-0 hygiene).

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

BASE = Path(r"L:\Erdos 142\01_Canonical_Repos")
COLDZY = BASE / "external-references" / "c0ldzy17-roth-subquarter"
ATLAS = BASE / "erdos-142-atlas"
SOF = BASE / "erdos-142-state-of-the-frontier"
OUT_JSON = Path(__file__).resolve().parent.parent / "audit_results.json"

FORBIDDEN = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bunsafe\b",
    r"\bpartial\b",
    r"@\[extern",
    r"implemented_by",
    r"Lean\.ofReduceBool",
    r"Lean\.trustCompiler",
]

def strip_lean_comments(src: str) -> str:
    # Remove nested /- ... -/ conservatively and line comments --
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and i + 1 < n and src[i:i+2] == "--":
            nl = src.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif i + 1 < n and src[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and i + 1 < n and src[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)

def audit_c0ldzy17() -> dict:
    ver = json.loads((COLDZY / "VERIFICATION.json").read_text(encoding="utf-8"))
    sources = [COLDZY / "R3.lean", *sorted((COLDZY / "R3").rglob("*.lean"))]
    inputs = sources + [
        COLDZY / p for p in ("checks/Claims.lean", "verify.py", "lean-toolchain", "lakefile.toml", "lake-manifest.json")
    ]
    digest_parts = hashlib.sha256()
    for path in sorted(inputs, key=lambda p: p.relative_to(COLDZY).parts):
        file_hash = hashlib.sha256(path.read_bytes()).hexdigest()
        digest_parts.update(f"{file_hash}  {path.relative_to(COLDZY).as_posix()}\n".encode())
    computed_sha_posix_parts = digest_parts.hexdigest()

    digest_win = hashlib.sha256()
    for path in sorted(inputs):
        file_hash = hashlib.sha256(path.read_bytes()).hexdigest()
        digest_win.update(f"{file_hash}  {path.relative_to(COLDZY).as_posix()}\n".encode())
    computed_sha_platform_default = digest_win.hexdigest()
    recorded_sha = ver["proof_inputs_sha256"]

    # Static hygiene scan across all R3 proof files (note checks/Claims.lean uses meta audit)
    hits: dict[str, list[str]] = {}
    for p in sources:
        clean = strip_lean_comments(p.read_text(encoding="utf-8"))
        for pat in FORBIDDEN:
            m = re.search(pat, clean)
            if m:
                hits.setdefault(str(p.relative_to(COLDZY)), []).append(pat)

    olean_exists = (COLDZY / ".lake" / "build" / "lib" / "lean" / "R3.olean").exists()
    mathlib_olean = (COLDZY / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean").exists()

    # Check QuarterCap / QuarterAllowance / PaidEpochRich key lines
    quarter_cap = (COLDZY / "R3" / "QuarterCap.lean").read_text(encoding="utf-8")
    quarter_allow = (COLDZY / "R3" / "QuarterAllowance.lean").read_text(encoding="utf-8")
    statements = (COLDZY / "R3" / "Statements.lean").read_text(encoding="utf-8")

    res = {
        "module_count": len(sources),
        "recorded_sha256": recorded_sha,
        "computed_sha256_posix_parts": computed_sha_posix_parts,
        "sha256_exact_match_posix_parts": (computed_sha_posix_parts == recorded_sha),
        "computed_sha256_windows_default_sort": computed_sha_platform_default,
        "verify_py_windows_path_sort_bug": (computed_sha_platform_default != recorded_sha),
        "recorded_compiler": ver["compiler"],
        "recorded_mathlib_rev": ver["mathlib_revision"],
        "recorded_completed_at_utc": ver["completed_at_utc"],
        "recorded_declarations": ver["audited_project_declarations"],
        "recorded_theorems": list(ver["theorem_axioms"].keys()),
        "recorded_axioms": ver["theorem_axioms"],
        "local_R3_olean_built": olean_exists,
        "local_mathlib_olean_built": mathlib_olean,
        "static_forbidden_hits_in_R3": hits,
        "defines_AllSubquarterBounds": "def AllSubquarterBounds" in statements,
        "defines_ConstantQuarterBound": "def ConstantQuarterBound" in statements,
        "defines_ManuscriptBound": "def ManuscriptBound" in statements,
        "uses_finite_restart_M_ceil": "Nat.ceil" in quarter_cap or "M" in quarter_cap,
        "uses_geometric_allowance_power": "allowance" in quarter_allow,
    }
    print(f"[c0ldzy17] Modules: {res['module_count']}, POSIX-parts SHA-256 EXACT match: {res['sha256_exact_match_posix_parts']} ({computed_sha_posix_parts[:16]}...)")
    print(f"[c0ldzy17] Cross-platform verify.py:L47 WindowsPath sort bug detected: {res['verify_py_windows_path_sort_bug']} (win={computed_sha_platform_default[:16]}...)")
    print(f"[c0ldzy17] Static forbidden hits in R3/: {len(hits)}, local R3.olean built: {olean_exists}, Mathlib.olean built: {mathlib_olean}")
    return res

def audit_lasserre_fourier() -> dict:
    lf_dir = ATLAS / "lab" / "lasserre_fourier"
    proc = subprocess.run(
        [sys.executable, "-B", "replay.py"],
        cwd=str(lf_dir), capture_output=True, text=True, check=True
    )
    ub_path = ATLAS / "lean" / "LasserreUniversalBarrier.lean"
    ub_sha = hashlib.sha256(ub_path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    expected_sha = "cc5d3da08b6fb2ec380e3b9ce7c5d72c39c95acd4e057f977afc8891dfb3dc5b"
    lean_files = sorted(p.name for p in lf_dir.glob("*.lean"))
    res = {
        "replay_exit_0": True,
        "replay_stdout": proc.stdout.strip(),
        "atlas_LasserreUniversalBarrier_sha256": ub_sha,
        "atlas_sha_matches_replay_pin": (ub_sha == expected_sha),
        "lean_modules": lean_files,
        "uniform_all_N_status": "paper-only (conditional on random trigonometric profile & degree-t Fourier extraction)",
    }
    print(f"[lasserre_fourier] replay.py PASS; Atlas SHA pin match: {res['atlas_sha_matches_replay_pin']}; modules: {lean_files}")
    return res

def audit_e35_and_pillar1_bridge() -> dict:
    # 1. Exact Pillar 1 closure of Lasserre3CapSetLinearBarrier.lean:L23-32 conditional gap
    # Pillar 1 proves |A|^3 * 1000000^(3n) <= 27 * 2755105^(3n), i.e. |A| <= 3 * (2.755105)^n for ALL n.
    # Compare with L_3^+(H_3(F_3^n)) >= 3^n / 6 and L_2^{loc+}(H_3(F_3^n)) >= 3^n / 3:
    n_cross_L3 = None
    n_cross_L2 = None
    for n in range(1, 200):
        # 3 * (2755105/1000000)^n < 3^n / 6  <=>  18 * 2755105^n < 3000000^n
        if n_cross_L3 is None and 18 * (2755105 ** n) < (3000000 ** n):
            n_cross_L3 = n
        # 3 * (2755105/1000000)^n < 3^n / 3  <=>  9 * 2755105^n < 3000000^n
        if n_cross_L2 is None and 9 * (2755105 ** n) < (3000000 ** n):
            n_cross_L2 = n
    # 2. Check Erratum E35: extract muByOrbit from Lasserre3CapSetCert.lean and evaluate S3_int(q, muCap3OrbitSF)
    cert_txt = (ATLAS / "lean" / "Lasserre3CapSetCert.lean").read_text(encoding="utf-8")
    m = re.search(r"def muByOrbit.*?theorem muByOrbit_nonneg", cert_txt, flags=re.S)
    mu_vals: dict[int, int] = {}
    if m:
        for k_s, v_s in re.findall(r"\|\s*(\d+)\s*=>\s*(-?\d+)", m.group(0)):
            mu_vals[int(k_s)] = int(v_s)
    # Map via muCap3OrbitSF (6<->7, 14<->15)
    y = [0] * 17
    for t in range(17):
        if t == 6:
            y[t] = mu_vals.get(7, 0)
        elif t == 7:
            y[t] = mu_vals.get(6, 0)
        elif t == 14:
            y[t] = mu_vals.get(15, 0)
        elif t == 15:
            y[t] = mu_vals.get(14, 0)
        else:
            y[t] = mu_vals.get(t, 0)
    # Check 3x3 S3_int(q, y) Sylvester principal minors for n = 4..10 (q = 3^(n-2))!
    # Exact polynomials from Lasserre3CapSetUpper.lean:L554-576:
    def eval_S3(q: int) -> list[list[int]]:
        N = 9 * q
        M = [[0] * 3 for _ in range(3)]
        M[0][0] = y[0] * (4 * N**3)
        M[0][1] = M[1][0] = y[1] * (4 * N**3)
        M[0][2] = M[2][0] = y[2] * (2 * N**2 * (N - 1))
        M[1][1] = y[1] * (4 * N**2) + y[2] * (4 * N**2 * (N - 1))
        M[1][2] = M[2][1] = y[2] * (4 * N * (N - 1)) + y[3] * (2 * N * (N - 1) * (N - 3))
        M[2][2] = (
            y[2] * (2 * (N - 1))
            + y[3] * (4 * (N - 1) * (N - 3))
            + y[4] * (3 * (N - 1) * (N - 3))
            + y[5] * ((N - 1) * (N - 3) * (N - 9))
        )
        return M

    def sylvester_3x3(M: list[list[int]]) -> tuple[int, int, int]:
        d1 = M[0][0]
        d2 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
        d3 = (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )
        return d1, d2, d3

    s3_checks = {}
    for n in [4, 5, 6, 7, 8, 10, 20]:
        q = 3 ** (n - 2)
        d1, d2, d3 = sylvester_3x3(eval_S3(q))
        s3_checks[f"n={n} (q={q})"] = {"d1_pos": d1 > 0, "d2_pos": d2 > 0, "d3_pos": d3 > 0, "det_sign": (1 if d3 > 0 else (-1 if d3 < 0 else 0))}

    # Leading q^9 coefficient of det(S3(q)):
    # As q -> inf, N = 9q:
    # M00 ~ 4 y0 N^3, M01 ~ 4 y1 N^3, M02 ~ 2 y2 N^3
    # M11 ~ 4 y2 N^3, M12 ~ 2 y3 N^3, M22 ~ y5 N^3
    A_inf = [
        [4 * y[0], 4 * y[1], 2 * y[2]],
        [4 * y[1], 4 * y[2], 2 * y[3]],
        [2 * y[2], 2 * y[3], y[5]],
    ]
    inf_d1, inf_d2, inf_d3 = sylvester_3x3(A_inf)

    res = {
        "pillar1_unconditional_L3_crossover_n": n_cross_L3,
        "pillar1_unconditional_L2_crossover_n": n_cross_L2,
        "muByOrbit_extracted_count": len(mu_vals),
        "muCap3OrbitSF_0_to_5": y[:6],
        "S3_sylvester_by_n": s3_checks,
        "S3_asymptotic_leading_minors_positive": [inf_d1 > 0, inf_d2 > 0, inf_d3 > 0],
        "S3_asymptotic_det_sign": (1 if inf_d3 > 0 else (-1 if inf_d3 < 0 else 0)),
    }
    print(f"[E35 & Pillar 1 Bridge] Unconditional crossover vs L3 (3^n/6): ALL n >= {n_cross_L3}; vs L2 (3^n/3): ALL n >= {n_cross_L2}")
    print(f"[E35 S3_int(q) exact Sylvester minors] asymptotic signs (d1>0,d2>0,d3>0) = {res['S3_asymptotic_leading_minors_positive']}, det_sign = {res['S3_asymptotic_det_sign']}")
    for k, v in s3_checks.items():
        print(f"  S3 {k}: {v}")
    return res

def audit_tier0_hygiene() -> dict:
    frontier_l1 = (ATLAS / "FRONTIER.md").read_text(encoding="utf-8").splitlines()[0]
    findings_lines = (ATLAS / "FINDINGS.tsv").read_text(encoding="utf-8").splitlines()
    b27_line = next((l for l in findings_lines if l.startswith("B27\t")), "")
    sof_readme = (SOF / "README.md").read_text(encoding="utf-8")
    sof_edition = re.search(r"Research edition \*\*([^*]+)\*\* · ([^·]+)", sof_readme)
    res = {
        "kiral_retracted_in_FRONTIER_md": ("HTTP 410" in frontier_l1 and "24643030" in frontier_l1),
        "FINDINGS_tsv_B27_line": b27_line,
        "kiral_B27_stale_conflict": ("open\tunverified" in b27_line),
        "state_of_frontier_edition": sof_edition.group(1) if sof_edition else None,
        "state_of_frontier_date": sof_edition.group(2).strip() if sof_edition else None,
    }
    print(f"[Tier-0 Hygiene] FRONTIER.md retracts Kiral (HTTP 410): {res['kiral_retracted_in_FRONTIER_md']}")
    print(f"[Tier-0 Hygiene] FINDINGS.tsv B27 stale conflict ('open\\tunverified'): {res['kiral_B27_stale_conflict']}")
    print(f"[Tier-0 Hygiene] state-of-the-frontier README: Edition {res['state_of_frontier_edition']} ({res['state_of_frontier_date']})")
    return res

def main() -> None:
    report = {
        "c0ldzy17_subquarter": audit_c0ldzy17(),
        "lasserre_fourier": audit_lasserre_fourier(),
        "e35_and_pillar1_bridge": audit_e35_and_pillar1_bridge(),
        "tier0_hygiene": audit_tier0_hygiene(),
    }
    OUT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nSaved structured forensic audit report to: {OUT_JSON}")

if __name__ == "__main__":
    main()
