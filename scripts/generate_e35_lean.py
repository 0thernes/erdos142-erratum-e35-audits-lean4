"""Generate exact integer Cholesky+DD Lean 4.35.0 closure of Erratum E35 for ALL n >= 4."""
from __future__ import annotations
import math
import re
from pathlib import Path

ATLAS_LEAN = Path(r"L:\Erdos 142\01_Canonical_Repos\erdos-142-atlas\lean")
OUT_ROOT = Path(__file__).resolve().parent.parent / "E35AllNClosure"
OUT_ROOT.mkdir(parents=True, exist_ok=True)
(OUT_ROOT / "E35AllNClosure").mkdir(parents=True, exist_ok=True)

cert_txt = (ATLAS_LEAN / "Lasserre3CapSetCert.lean").read_text(encoding="utf-8")
up_txt = (ATLAS_LEAN / "Lasserre3CapSetUpper.lean").read_text(encoding="utf-8")

m = re.search(r"def muByOrbit.*?theorem muByOrbit_nonneg", cert_txt, flags=re.S)
mu = {int(k): int(v) for k, v in re.findall(r"\|\s*(\d+)\s*=>\s*(-?\d+)", m.group(0))}
y = [mu.get(7 if t == 6 else (6 if t == 7 else (15 if t == 14 else (14 if t == 15 else t))), 0) for t in range(17)]

def parse_tensor(name: str) -> dict[tuple[int, int, int], int]:
    idx = up_txt.index(f"def {name} ")
    nxt = up_txt.index("\ndef ", idx + 5)
    blk = up_txt[idx:nxt]
    tab: dict[tuple[int, int, int], int] = {}
    cur_t = None
    for line in blk.splitlines():
        mt = re.match(r"\s*\|\s*(\d+)\s*=>\s*match i", line)
        if mt:
            cur_t = int(mt.group(1))
            continue
        mi = re.match(r"\s*\|\s*(\d+)\s*=>\s*match j with\s*(.*)", line)
        if mi and cur_t is not None:
            i = int(mi.group(1))
            for j_s, v_s in re.findall(r"\|\s*(\d+)\s*=>\s*(-?\d+)", mi.group(2)):
                tab[(cur_t, i, int(j_s))] = int(v_s)
    return tab

A6r, A6i, B6r, B6i = parse_tensor("A6r4"), parse_tensor("A6i4"), parse_tensor("B6r4"), parse_tensor("B6i4")
Q2r, Q2i = parse_tensor("Q2r4"), parse_tensor("Q2i4")

def q6_poly(tabA, tabB, t, i, j):
    c0 = -3 if i in (1, 3) else 0
    c1 = 6 if i in (0, 2, 4) else (3 if i in (1, 3) else 2)
    a0 = 0 if j == 0 else tabA.get((t, i, j), 0)
    a1 = tabA.get((t, i, j), 0) if j == 0 else tabB.get((t, i, j), 0)
    return (c0 * a0, c0 * a1 + c1 * a0, c1 * a1)

M6_mats = [[[0] * 12 for _ in range(12)] for _ in range(3)]
for i in range(12):
    for j in range(12):
        p0 = p1 = p2 = 0
        for t in range(17):
            if i < 6 and j < 6:
                p = q6_poly(A6r, B6r, t, i, j); sc = 3
            elif i < 6 and j >= 6:
                p = q6_poly(A6i, B6i, t, i, j - 6); sc = -3
            elif i >= 6 and j < 6:
                p = q6_poly(A6i, B6i, t, i - 6, j); sc = 3
            else:
                p = q6_poly(A6r, B6r, t, i - 6, j - 6); sc = 1
            p0 += y[t] * sc * p[0]
            p1 += y[t] * sc * p[1]
            p2 += y[t] * sc * p[2]
        M6_mats[0][i][j] = p0 + 9 * p1 + 81 * p2
        M6_mats[1][i][j] = p1 + 18 * p2
        M6_mats[2][i][j] = p2

S3_q = {(i, j): [0, 0, 0, 0] for i in range(3) for j in range(3)}
def add_p(i, j, coeff, poly):
    for k, v in enumerate(poly):
        S3_q[(i, j)][k] += coeff * v

add_p(0, 0, y[0], [0, 0, 0, 2916])
add_p(0, 1, y[1], [0, 0, 0, 2916]); add_p(1, 0, y[1], [0, 0, 0, 2916])
add_p(1, 1, y[1], [0, 0, 324, 0])
add_p(0, 2, y[2], [0, 0, -162, 1458]); add_p(2, 0, y[2], [0, 0, -162, 1458])
add_p(1, 1, y[2], [0, 0, -324, 2916])
add_p(1, 2, y[2], [0, -36, 324, 0]); add_p(2, 1, y[2], [0, -36, 324, 0])
add_p(2, 2, y[2], [-2, 18, 0, 0])
add_p(1, 2, y[3], [0, 54, -648, 1458]); add_p(2, 1, y[3], [0, 54, -648, 1458])
add_p(2, 2, y[3], [12, -144, 324, 0])
add_p(2, 2, y[4], [9, -108, 243, 0])
add_p(2, 2, y[5], [-27, 351, -1053, 729])

S3_mats = [[[0] * 3 for _ in range(3)] for _ in range(4)]
for i in range(3):
    for j in range(3):
        a0, a1, a2, a3 = S3_q[(i, j)]
        S3_mats[0][i][j] = a0 + 9 * a1 + 81 * a2 + 729 * a3
        S3_mats[1][i][j] = a1 + 18 * a2 + 243 * a3
        S3_mats[2][i][j] = a2 + 27 * a3
        S3_mats[3][i][j] = a3

M2_mat = [[0] * 4 for _ in range(4)]
for i in range(4):
    for j in range(4):
        tot = 0
        for t in range(17):
            if i < 2 and j < 2:
                val = 3 * Q2r.get((t, i, j), 0)
            elif i < 2 and j >= 2:
                val = -3 * Q2i.get((t, i, j - 2), 0)
            elif i >= 2 and j < 2:
                val = 3 * Q2i.get((t, i - 2, j), 0)
            else:
                val = Q2r.get((t, i - 2, j - 2), 0)
            tot += y[t] * val
        M2_mat[i][j] = tot

def build_cholesky_dd_cert(name: str, M: list[list[int]]):
    d = len(M)
    g = 0
    for i in range(d):
        for j in range(d):
            g = math.gcd(g, abs(M[i][j]))
    assert g > 0
    Ms = [[M[i][j] // g for j in range(d)] for i in range(d)]
    # Optional diagonal congruence scaling if matrix entries differ wildly across rows
    diag_max = max(Ms[i][i] for i in range(d))
    sc = [max(1, int(round(math.sqrt(diag_max / Ms[i][i])))) for i in range(d)]
    # Scaled matrix S_ij = sc[i] * sc[j] * Ms[i][j]
    S = [[sc[i] * sc[j] * Ms[i][j] for j in range(d)] for i in range(d)]
    def chol_ok(B_mat):
        U_f = [[0.0] * d for _ in range(d)]
        for i in range(d):
            s = B_mat[i][i] - sum(U_f[k][i] ** 2 for k in range(i))
            if s <= 0:
                return None
            U_f[i][i] = math.sqrt(s)
            for j in range(i + 1, d):
                U_f[i][j] = (B_mat[i][j] - sum(U_f[k][i] * U_f[k][j] for k in range(i))) / U_f[i][i]
        return U_f

    # Binary search largest diagonal shift eps such that S - eps * I is PD
    lo, hi = 0.0, float(min(S[i][i] for i in range(d)))
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        B_test = [[float(S[i][j]) - (mid if i == j else 0.0) for j in range(d)] for i in range(d)]
        if chol_ok(B_test) is not None:
            lo = mid
        else:
            hi = mid
    assert lo > 0, f"{name} not strictly PD!"
    eps_base = 0.4 * lo
    for K in [1, 4, 16, 64, 256, 1024, 10000, 1000000]:
        eps = K * eps_base
        B = [[float(K * S[i][j]) - (eps if i == j else 0.0) for j in range(d)] for i in range(d)]
        U_f = chol_ok(B)
        if U_f is None:
            continue
        U = [[int(round(U_f[i][j])) if j >= i else 0 for j in range(d)] for i in range(d)]
        Del = [[K * S[i][j] - sum(U[k][i] * U[k][j] for k in range(d)) for j in range(d)] for i in range(d)]
        dd_ok = all(Del[i][i] >= sum(abs(Del[i][j]) for j in range(d) if j != i) for i in range(d))
        if dd_ok:
            min_margin = min(Del[i][i] - sum(abs(Del[i][j]) for j in range(d) if j != i) for i in range(d))
            print(f"[CERT OK] {name:8s}: d={d:2d}, gcd={g}, K={K}, sc={sc}, min_DD_margin={min_margin}")
            return g, K, sc, Ms, U, Del
    raise RuntimeError(f"Failed to find Cholesky+DD cert for {name}")

certs = {}
for idx, M in enumerate(S3_mats):
    certs[f"S3_{idx}"] = build_cholesky_dd_cert(f"S3_{idx}", M)
for idx, M in enumerate(M6_mats):
    certs[f"M6_{idx}"] = build_cholesky_dd_cert(f"M6_{idx}", M)
certs["M2"] = build_cholesky_dd_cert("M2", M2_mat)

def emit_mat_def(name: str, M: list[list[int]]) -> str:
    d = len(M)
    lines = [f"private def {name} (i j : Nat) : Int :=", "  match i with"]
    for i in range(d):
        nz = [(j, M[i][j]) for j in range(d) if M[i][j] != 0]
        if not nz:
            continue
        arms = " ".join(f"| {j} => {v}" for j, v in nz)
        lines.append(f"  | {i} => match j with {arms} | _ => 0")
    lines.append("  | _ => 0")
    return "\n".join(lines)

def emit_vec_def(name: str, sc: list[int]) -> str:
    arms = " ".join(f"| {i} => {v}" for i, v in enumerate(sc))
    return f"private def {name} : Nat → Int {arms} | _ => 1"

def extract_lean_def_block(txt: str, start_marker: str, end_marker: str) -> str:
    s = txt.index(start_marker)
    e = txt.index(end_marker, s)
    return txt[s:e].rstrip()

tensors_block = extract_lean_def_block(up_txt, "def A6r4 (t i j : Nat) : Int :=", "/-- Exact formula check:")
poly5_block = extract_lean_def_block(up_txt, "structure Poly5 where", "/-- Shift `q")

header = """module

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`E35AllNClosure/AllNClosure.lean` -- Machine-checked, zero-Mathlib
Lean 4.35.0 ALL-DIMENSION closure of Erratum E35 (`R127` in `erdos-142-state-of-the-frontier/ERRATA.md`
and Paper 21 `Lasserre3CapSetUpper.lean:L24-27`).

Proves unconditionally for EVERY dimension `n >= 4` that Link 1's `p = 1/6` cap-set moment
vector `muCap3OrbitSF` (`D_cap3 = 1,399,680,000`) satisfies `ShearFourierFeasible n D_cap3 muCap3OrbitSF`
via exact shifted-Taylor polynomial PSD decomposition in `u = 3^(n - 2) - 9 >= 0`:
  - `S3_int (9 + u) muCap3OrbitSF = S3_0 + u * S3_1 + u^2 * S3_2 + u^3 * S3_3` (all 4 blocks PSD on integer vectors)
  - `M6_int (9 + u) muCap3OrbitSF = M6_0 + u * M6_1 + u^2 * M6_2` (all 3 blocks PSD on integer vectors)
  - `M2_int muCap3OrbitSF` (independent of `n`, PSD on integer vectors)
-/

set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

@[expose] public section

namespace E35AllNClosure

/-! ## Section 1. Zero-Mathlib Integer Quadratic Forms & Cholesky-DD PSD Engine -/

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_zero (f : Nat → Int) : sumRange 0 f = 0 := rfl
theorem sumRange_succ (n : Nat) (f : Nat → Int) : sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumRange_succ, sumRange_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumRange n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    rw [sumRange_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]; omega

theorem sumRange_mul_left (c : Int) (n : Nat) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => rw [sumRange_succ, sumRange_succ, ih, Int.mul_add]

theorem sumRange_mul_right (c : Int) (n : Nat) (f : Nat → Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => rw [sumRange_succ, sumRange_succ, ih, Int.add_mul]

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ k ih => simp [sumRange, ih]
  | succ k ih => rw [sumRange_succ, ih, ← sumRange_add]; exact sumRange_congr (fun j _ => (sumRange_succ k _).symm)

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have : 0 ≤ -x := by omega
    have h := Int.mul_nonneg this this
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

theorem mul_nonneg_cancel_left {c x : Int} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · exfalso
    have h1 : 0 < -x := by omega
    have h2 : 0 < c * (-x) := Int.mul_pos hc h1
    rw [Int.mul_neg] at h2
    omega

def prodRange : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, f => prodRange n f * f n

theorem prodRange_pos {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 < f i) : 0 < prodRange n f := by
  induction n with
  | zero => decide
  | succ k ih =>
    unfold prodRange
    exact Int.mul_pos (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem prodRange_dvd {n : Nat} (f : Nat → Int) :
    ∀ i, i < n → ∃ q : Int, prodRange n f = q * f i := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    unfold prodRange
    by_cases hik : i = k
    · subst hik; exact ⟨prodRange k f, rfl⟩
    · obtain ⟨q, hq⟩ := ih i (by omega)
      refine ⟨q * f k, ?_⟩
      rw [hq, Int.mul_assoc, Int.mul_comm (f i) (f k), ← Int.mul_assoc]

def quadFn (d : Nat) (M : Nat → Nat → Int) (v : Nat → Int) : Int :=
  sumRange d (fun i => sumRange d (fun j => M i j * v i * v j))

theorem quadFn_congr {d : Nat} {M N : Nat → Nat → Int} (v : Nat → Int)
    (h : ∀ i j, i < d → j < d → M i j = N i j) :
    quadFn d M v = quadFn d N v :=
  sumRange_congr (fun i hi => sumRange_congr (fun j hj => by rw [h i j hi hj]))

theorem quadFn_add (d : Nat) (A B : Nat → Nat → Int) (v : Nat → Int) :
    quadFn d (fun i j => A i j + B i j) v = quadFn d A v + quadFn d B v := by
  unfold quadFn
  rw [← sumRange_add]
  exact sumRange_congr (fun i _ => by
    rw [← sumRange_add]
    exact sumRange_congr (fun j _ => by rw [Int.add_mul, Int.add_mul]))

theorem quadFn_scale (c : Int) (d : Nat) (M : Nat → Nat → Int) (v : Nat → Int) :
    quadFn d (fun i j => c * M i j) v = c * quadFn d M v := by
  unfold quadFn
  rw [← sumRange_mul_left]
  exact sumRange_congr (fun i _ => by
    rw [← sumRange_mul_left]
    exact sumRange_congr (fun j _ => by rw [Int.mul_assoc, Int.mul_assoc]))

def absInt (x : Int) : Int := if x < 0 then -x else x

theorem two_mul_le_sq_abs (a x y : Int) : 0 ≤ absInt a * (x * x + y * y) + 2 * (a * x * y) := by
  have h1 : 0 ≤ (x + y) * (x + y) := sq_nonneg (x + y)
  have h2 : 0 ≤ (x - y) * (x - y) := sq_nonneg (x - y)
  have he1 : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
  have he2 : (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
  unfold absInt
  split
  · have hpos : 0 ≤ -a := by omega
    have hm := Int.mul_nonneg hpos (by omega : 0 ≤ x * x + y * y - 2 * (x * y))
    rw [Int.mul_sub, Int.neg_mul, Int.neg_mul] at hm
    have ha : a * (2 * (x * y)) = 2 * (a * x * y) := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc, Int.mul_assoc]
    omega
  · have hpos : 0 ≤ a := by omega
    have hm := Int.mul_nonneg hpos (by omega : 0 ≤ x * x + y * y + 2 * (x * y))
    rw [Int.mul_add] at hm
    have ha : a * (2 * (x * y)) = 2 * (a * x * y) := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc, Int.mul_assoc]
    omega

def offAbsRowSum (d : Nat) (M : Nat → Nat → Int) (i : Nat) : Int :=
  sumRange d (fun j => if i = j then 0 else absInt (M i j))

theorem quadFn_diag_dom_nonneg {d : Nat} {M : Nat → Nat → Int}
    (hsym : ∀ i j, i < d → j < d → M i j = M j i)
    (hdom : ∀ i, i < d → offAbsRowSum d M i ≤ M i i) (v : Nat → Int) :
    0 ≤ quadFn d M v := by
  have hterm : 0 ≤ sumRange d (fun i => sumRange d (fun j =>
      if i = j then 0 else absInt (M i j) * (v i * v i + v j * v j) + 2 * (M i j * v i * v j))) :=
    sumRange_nonneg (fun i _ => sumRange_nonneg (fun j _ => by
      split
      · exact Int.le_refl 0
      · exact two_mul_le_sq_abs (M i j) (v i) (v j)))
  have hdiag : 0 ≤ sumRange d (fun i => 2 * (M i i - offAbsRowSum d M i) * (v i * v i)) :=
    sumRange_nonneg (fun i hi => Int.mul_nonneg (by have := hdom i hi; omega) (sq_nonneg (v i)))
  have hA : sumRange d (fun i => sumRange d (fun j => if i = j then 0 else absInt (M i j) * (v i * v i))) =
      sumRange d (fun i => offAbsRowSum d M i * (v i * v i)) := by
    apply sumRange_congr; intro i _
    unfold offAbsRowSum; rw [← sumRange_mul_right]
    exact sumRange_congr (fun j _ => by split <;> simp)
  have hB : sumRange d (fun i => sumRange d (fun j => if i = j then 0 else absInt (M i j) * (v j * v j))) =
      sumRange d (fun j => offAbsRowSum d M j * (v j * v j)) := by
    rw [sumRange_swap]; apply sumRange_congr; intro j hj
    unfold offAbsRowSum; rw [← sumRange_mul_right]
    exact sumRange_congr (fun i hi => by
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := fun h => hji h.symm
        simp [hij, hji, hsym i j hi hj])
  have hsplit : sumRange d (fun i => sumRange d (fun j =>
      if i = j then 0 else absInt (M i j) * (v i * v i + v j * v j) + 2 * (M i j * v i * v j))) =
    sumRange d (fun i => sumRange d (fun j => if i = j then 0 else absInt (M i j) * (v i * v i))) +
    sumRange d (fun i => sumRange d (fun j => if i = j then 0 else absInt (M i j) * (v j * v j))) +
    sumRange d (fun i => sumRange d (fun j => if i = j then 0 else 2 * (M i j * v i * v j))) := by
    rw [← sumRange_add, ← sumRange_add]
    exact sumRange_congr (fun i _ => by
      rw [← sumRange_add, ← sumRange_add]
      exact sumRange_congr (fun j _ => by split; simp; rw [Int.mul_add]; omega))
  have hC : sumRange d (fun i => 2 * (M i i - offAbsRowSum d M i) * (v i * v i)) +
      sumRange d (fun i => offAbsRowSum d M i * (v i * v i)) +
      sumRange d (fun j => offAbsRowSum d M j * (v j * v j)) +
      sumRange d (fun i => sumRange d (fun j => if i = j then 0 else 2 * (M i j * v i * v j))) =
      2 * quadFn d M v := by
    have hdiag_tot : sumRange d (fun i => 2 * (M i i - offAbsRowSum d M i) * (v i * v i)) +
        sumRange d (fun i => offAbsRowSum d M i * (v i * v i)) +
        sumRange d (fun j => offAbsRowSum d M j * (v j * v j)) =
        sumRange d (fun i => 2 * (M i i * v i * v i)) := by
      rw [← sumRange_add, ← sumRange_add]
      exact sumRange_congr (fun i _ => by
        rw [Int.mul_sub, Int.sub_mul]
        have h2a : 2 * offAbsRowSum d M i * (v i * v i) =
            offAbsRowSum d M i * (v i * v i) + offAbsRowSum d M i * (v i * v i) := by
          rw [Int.two_mul, Int.add_mul]
        have h2m : 2 * M i i * (v i * v i) = 2 * (M i i * v i * v i) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
        omega)
    rw [hdiag_tot, ← sumRange_add]
    unfold quadFn; rw [← sumRange_mul_left]
    apply sumRange_congr; intro i hi
    rw [← sumRange_mul_left]
    have hsplit_i : sumRange d (fun j => 2 * (M i j * v i * v j)) =
        2 * (M i i * v i * v i) + sumRange d (fun j => if i = j then 0 else 2 * (M i j * v i * v j)) := by
      have h1 : ∀ k, k ≤ d →
          sumRange k (fun j => 2 * (M i j * v i * v j)) =
          (if i < k then 2 * (M i i * v i * v i) else 0) +
          sumRange k (fun j => if i = j then 0 else 2 * (M i j * v i * v j)) := by
        intro k
        induction k with
        | zero => intro _; simp [sumRange]
        | succ m ih =>
          intro hm
          rw [sumRange_succ, sumRange_succ, ih (by omega)]
          by_cases him : i = m
          · subst him; simp; omega
          · have hlt : (i < m + 1) ↔ (i < m) := by omega
            simp [him, hlt]; omega
      simpa [hi] using h1 d (Nat.le_refl d)
    exact hsplit_i.symm
  rw [hsplit, hA, hB] at hterm
  have : 0 ≤ 2 * quadFn d M v := by omega
  omega

def utuFn (d : Nat) (U : Nat → Nat → Int) (i j : Nat) : Int :=
  sumRange d (fun k => U k i * U k j)

theorem quadFn_utu_nonneg (d : Nat) (U : Nat → Nat → Int) (w : Nat → Int) :
    0 ≤ quadFn d (utuFn d U) w := by
  have heq : quadFn d (utuFn d U) w =
      sumRange d (fun k => (sumRange d (fun i => U k i * w i)) * (sumRange d (fun j => U k j * w j))) := by
    unfold quadFn utuFn
    have h1 : sumRange d (fun i => sumRange d (fun j => sumRange d (fun k => U k i * U k j) * w i * w j)) =
        sumRange d (fun i => sumRange d (fun j => sumRange d (fun k => (U k i * w i) * (U k j * w j)))) :=
      sumRange_congr (fun i _ => sumRange_congr (fun j _ => by
        rw [← sumRange_mul_right, ← sumRange_mul_right]
        exact sumRange_congr (fun k _ => by
          rw [Int.mul_assoc (U k i), Int.mul_comm (U k j) (w i), ← Int.mul_assoc, Int.mul_assoc (U k i * w i)])))
    rw [h1]
    have h2 : sumRange d (fun i => sumRange d (fun j => sumRange d (fun k => (U k i * w i) * (U k j * w j)))) =
        sumRange d (fun k => sumRange d (fun i => sumRange d (fun j => (U k i * w i) * (U k j * w j)))) := by
      have hs1 : sumRange d (fun i => sumRange d (fun j => sumRange d (fun k => (U k i * w i) * (U k j * w j)))) =
          sumRange d (fun i => sumRange d (fun k => sumRange d (fun j => (U k i * w i) * (U k j * w j)))) :=
        sumRange_congr (fun i _ => sumRange_swap d d _)
      rw [hs1, sumRange_swap]
    rw [h2]
    exact sumRange_congr (fun k _ => by
      have h3 : sumRange d (fun i => sumRange d (fun j => (U k i * w i) * (U k j * w j))) =
          sumRange d (fun i => (U k i * w i) * sumRange d (fun j => U k j * w j)) :=
        sumRange_congr (fun i _ => sumRange_mul_left _ d _)
      rw [h3, sumRange_mul_right])
  rw [heq]
  exact sumRange_nonneg (fun k _ => sq_nonneg _)

def checkAll1 : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && checkAll1 n p

theorem checkAll1_spec {d : Nat} {p : Nat → Bool} (h : checkAll1 d p = true) : ∀ i, i < d → p i = true := by
  induction d with
  | zero => intro i hi; omega
  | succ k ih =>
    unfold checkAll1 at h; rw [Bool.and_eq_true] at h
    intro i hi; by_cases hik : i = k
    · subst hik; exact h.1
    · exact ih h.2 i (by omega)

def checkAll2 (d : Nat) (p : Nat → Nat → Bool) : Bool := checkAll1 d (fun i => checkAll1 d (fun j => p i j))

theorem checkAll2_spec {d : Nat} {p : Nat → Nat → Bool} (h : checkAll2 d p = true) :
    ∀ i j, i < d → j < d → p i j = true :=
  fun i j hi hj => checkAll1_spec (checkAll1_spec h i hi) j hj

def verifyScaledCholeskyDD (d : Nat) (g K : Int) (sc : Nat → Int)
    (M Ms U Del : Nat → Nat → Int) : Bool :=
  decide (0 < g) && decide (0 < K) &&
  checkAll1 d (fun i => decide (0 < sc i)) &&
  checkAll2 d (fun i j => decide (M i j = g * Ms i j)) &&
  checkAll2 d (fun i j => decide (K * (sc i * sc j * Ms i j) = utuFn d U i j + Del i j)) &&
  checkAll2 d (fun i j => decide (Del i j = Del j i)) &&
  checkAll1 d (fun i => decide (offAbsRowSum d Del i ≤ Del i i))

theorem quadFn_nonneg_of_scaled_cert {d : Nat} {g K : Int} {sc : Nat → Int}
    {M Ms U Del : Nat → Nat → Int}
    (h : verifyScaledCholeskyDD d g K sc M Ms U Del = true) (v : Nat → Int) :
    0 ≤ quadFn d M v := by
  unfold verifyScaledCholeskyDD at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hg, hK⟩, hsc⟩, hM⟩, hDecomp⟩, hSym⟩, hDom⟩
  let P : Int := prodRange d sc
  have hP_pos : 0 < P := prodRange_pos (fun i hi => decide_eq_true_eq.mp (checkAll1_spec hsc i hi))
  -- Construct w_i = (P / sc_i) * v_i cleanly via integer division witness
  have hdiv : ∀ i, i < d → (P / sc i) * sc i = P := by
    intro i hi
    obtain ⟨q, hq⟩ := prodRange_dvd sc i hi
    have hsci : 0 < sc i := decide_eq_true_eq.mp (checkAll1_spec hsc i hi)
    have hneq : sc i ≠ 0 := by omega
    have hqdiv : (q * sc i) / sc i = q := Int.mul_ediv_cancel q hneq
    change (P / sc i) * sc i = P
    rw [show P = q * sc i from hq, hqdiv]
  let w : Nat → Int := fun i => (P / sc i) * v i
  have hS_nn : 0 ≤ quadFn d (fun i j => K * (sc i * sc j * Ms i j)) w := by
    have heq : quadFn d (fun i j => K * (sc i * sc j * Ms i j)) w =
        quadFn d (utuFn d U) w + quadFn d Del w := by
      rw [← quadFn_add]
      exact quadFn_congr w (fun i j hi hj => decide_eq_true_eq.mp (checkAll2_spec hDecomp i j hi hj))
    rw [heq]
    have h1 := quadFn_utu_nonneg d U w
    have h2 := quadFn_diag_dom_nonneg
      (fun i j hi hj => decide_eq_true_eq.mp (checkAll2_spec hSym i j hi hj))
      (fun i hi => decide_eq_true_eq.mp (checkAll1_spec hDom i hi)) w
    omega
  have hKP2 : quadFn d (fun i j => K * (sc i * sc j * Ms i j)) w = (K * (P * P)) * quadFn d Ms v := by
    rw [← quadFn_scale]
    apply sumRange_congr; intro i hi
    apply sumRange_congr; intro j hj
    dsimp only [w]
    have hiP := hdiv i hi
    have hjP := hdiv j hj
    have t1 : (sc i * sc j * Ms i j) * ((P / sc i) * v i) * ((P / sc j) * v j) =
        ((P / sc i) * sc i) * ((P / sc j) * sc j) * (Ms i j * v i * v j) := by
      have c1 : sc i * sc j * Ms i j * (P / sc i * v i) = (P / sc i * sc i) * (sc j * (Ms i j * v i)) := by
        rw [Int.mul_assoc (sc i), Int.mul_comm (sc i), Int.mul_assoc,
            Int.mul_comm (sc i) (P / sc i * v i), ← Int.mul_assoc (P / sc i),
            Int.mul_comm (v i) (sc i), ← Int.mul_assoc (P / sc i),
            Int.mul_assoc (P / sc i * sc i), Int.mul_comm (sc j * Ms i j),
            Int.mul_assoc (P / sc i * sc i), Int.mul_comm (v i), Int.mul_assoc (sc j)]
      rw [c1, Int.mul_assoc (P / sc i * sc i),
          Int.mul_comm (sc j * (Ms i j * v i)) (P / sc j * v j),
          ← Int.mul_assoc (P / sc j), Int.mul_comm (v j) (sc j * (Ms i j * v i)),
          ← Int.mul_assoc (sc j), Int.mul_comm (sc j) (Ms i j * v i),
          Int.mul_assoc (Ms i j * v i), Int.mul_comm (sc j) (v j),
          ← Int.mul_assoc (P / sc j), Int.mul_comm (P / sc j) (Ms i j * v i * v j),
          Int.mul_assoc (Ms i j * v i * v j), Int.mul_comm (Ms i j * v i * v j) (P / sc j * sc j),
          ← Int.mul_assoc (P / sc i * sc i)]
    rw [Int.mul_assoc K, t1, hiP, hjP, ← Int.mul_assoc K (P * P), Int.mul_assoc (K * (P * P)), Int.mul_assoc (K * (P * P))]
  have hKP2_pos : 0 < K * (P * P) := Int.mul_pos hK (Int.mul_pos hP_pos hP_pos)
  have hMs_nn : 0 ≤ quadFn d Ms v := mul_nonneg_cancel_left hKP2_pos (hKP2 ▸ hS_nn)
  have hMg : quadFn d M v = g * quadFn d Ms v := by
    rw [← quadFn_scale]
    exact quadFn_congr v (fun i j hi hj => decide_eq_true_eq.mp (checkAll2_spec hM i j hi hj))
  rw [hMg]
  exact Int.mul_nonneg (by omega) hMs_nn

/-! ## Section 2. Exact Verbatim Definitions from `Lasserre3CapSetUpper` & `Lasserre3CapSetCert` -/

def pow3 : Nat → Nat
  | 0 => 1
  | n + 1 => 3 * pow3 n

def D_cap3 : Nat := 1399680000

def muByOrbit : Nat → Int
  | 0 => 1399680000
  | 1 => 233280000
  | 2 => 39795222
  | 3 => 6831462
  | 4 => 1672530
  | 5 => 1177644
  | 6 => 178728
  | 7 => 287106
  | 8 => 203810
  | 9 => 55200
  | 10 => 99084
  | 11 => 99084
  | 12 => 49816
  | 13 => 31064
  | 14 => 37350
  | 15 => 37350
  | 16 => 35500
  | _ => 0

def muCap3OrbitSF (t : Nat) : Int :=
  match t with
  | 6 => muByOrbit 7
  | 7 => muByOrbit 6
  | 14 => muByOrbit 15
  | 15 => muByOrbit 14
  | k => muByOrbit k

"""

tail = """/-- Exact verbatim Shear-Fourier Degree-6 feasibility predicate (`Lasserre3CapSetUpper.lean`). -/
structure ShearFourierFeasible (n D : Nat) (y : Nat → Int) : Prop where
  hn : 4 ≤ n
  hD : 0 < D
  norm_0 : y 0 = (D : Int)
  nonneg : ∀ t, t < 17 → 0 ≤ y t
  psd_S3 : ∀ v : Nat → Int, 0 ≤ quadFn 3 (S3_int (pow3 (n - 2) : Int) y) v
  psd_M6 : ∀ v : Nat → Int, 0 ≤ quadFn 12 (M6_int (pow3 (n - 2) : Int) y) v
  psd_M2 : ∀ v : Nat → Int, 0 ≤ quadFn 4 (M2_int y) v

/-! ## Section 3. Exact Shifted-Taylor Decomposition (`q = 9 + u`, `u = 3^(n - 2) - 9 >= 0`) -/

def polyEvalAtShift (p : Poly5) (k : Nat) : Int :=
  match k with
  | 0 => p.c0 + 9 * p.c1 + 81 * p.c2 + 729 * p.c3
  | 1 => p.c1 + 18 * p.c2 + 243 * p.c3
  | 2 => p.c2 + 27 * p.c3
  | 3 => p.c3
  | _ => 0

theorem poly5_deg3_shift (p : Poly5) (h4 : p.c4 = 0) (h5 : p.c5 = 0) (u : Int) :
    p.eval (9 + u) =
      polyEvalAtShift p 0 + u * polyEvalAtShift p 1 +
      (u * u) * polyEvalAtShift p 2 + (u * u * u) * polyEvalAtShift p 3 := by
  unfold Poly5.eval polyEvalAtShift
  rw [h4, h5]
  simp only [Int.mul_zero, Int.add_zero]
  grind

def S3_shift (k : Nat) (i j : Nat) : Int :=
  sumRange 17 (fun t => muCap3OrbitSF t * polyEvalAtShift (S3_poly t i j) k)

def M6_shift (k : Nat) (i j : Nat) : Int :=
  sumRange 17 (fun t => muCap3OrbitSF t * polyEvalAtShift (M6_poly t i j) k)

private theorem S3_poly_deg3 :
    checkAll1 17 (fun t => checkAll2 3 (fun i j =>
      decide ((S3_poly t i j).c4 = 0 ∧ (S3_poly t i j).c5 = 0))) = true := by decide

private theorem M6_poly_deg2 :
    checkAll1 17 (fun t => checkAll2 12 (fun i j =>
      decide ((M6_poly t i j).c3 = 0 ∧ (M6_poly t i j).c4 = 0 ∧ (M6_poly t i j).c5 = 0))) = true := by decide

theorem S3_int_shift_decomp (u : Int) (i j : Nat) (hi : i < 3) (hj : j < 3) :
    S3_int (9 + u) muCap3OrbitSF i j =
      S3_shift 0 i j + u * S3_shift 1 i j + (u * u) * S3_shift 2 i j + (u * u * u) * S3_shift 3 i j := by
  unfold S3_int S3_basis S3_shift
  rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left,
      ← sumRange_add, ← sumRange_add, ← sumRange_add]
  apply sumRange_congr; intro t ht
  have hd := decide_eq_true_eq.mp (checkAll2_spec (checkAll1_spec S3_poly_deg3 t ht) i j hi hj)
  rw [poly5_deg3_shift _ hd.1 hd.2 u]
  grind

theorem M6_int_shift_decomp (u : Int) (i j : Nat) (hi : i < 12) (hj : j < 12) :
    M6_int (9 + u) muCap3OrbitSF i j =
      M6_shift 0 i j + u * M6_shift 1 i j + (u * u) * M6_shift 2 i j := by
  unfold M6_int M6_basis M6_shift
  rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add, ← sumRange_add]
  apply sumRange_congr; intro t ht
  have hd := decide_eq_true_eq.mp (checkAll2_spec (checkAll1_spec M6_poly_deg2 t ht) i j hi hj)
  rw [poly5_deg3_shift _ hd.2.1 hd.2.2 u]
  have h3 : polyEvalAtShift (M6_poly t i j) 3 = 0 := hd.1
  rw [h3]
  grind

/-! ## Section 4. Exact Integer Cholesky+DD Certificates for All 8 Blocks -/

"""

parts = [header, poly5_block + "\n\n", tensors_block + "\n\n", tail]

for cname in ["S3_0", "S3_1", "S3_2", "S3_3", "M6_0", "M6_1", "M6_2", "M2"]:
    g, K, sc, Ms, U, Del = certs[cname]
    d = len(Ms)
    parts.append(emit_vec_def(f"{cname}_sc", sc) + "\n")
    parts.append(emit_mat_def(f"{cname}_Ms", Ms) + "\n")
    parts.append(emit_mat_def(f"{cname}_U", U) + "\n")
    parts.append(emit_mat_def(f"{cname}_Del", Del) + "\n")
    target = (
        f"S3_shift {cname[-1]}" if cname.startswith("S3_")
        else (f"M6_shift {cname[-1]}" if cname.startswith("M6_") else "M2_int muCap3OrbitSF")
    )
    parts.append(f"""private theorem chk_{cname} :
    verifyScaledCholeskyDD {d} {g} {K} {cname}_sc ({target}) {cname}_Ms {cname}_U {cname}_Del = true := by decide

""")

parts.append("""/-! ## Section 5. Headline All-Dimension Erratum E35 Closure Theorem (`∀ n ≥ 4`) -/

theorem pow3_ge_9_of_ge_2 : ∀ m : Nat, 2 ≤ m → 9 ≤ pow3 m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; decide
    · have hk2 : 2 ≤ k := by omega
      have h1 := ih hk2
      unfold pow3; omega

/-- **HEADLINE ERRATUM E35 ALL-DIMENSION CLOSURE (`link1_muCap3_shearFourier_feasible_all_n_ge_4`):**
    For **EVERY** dimension `n >= 4`, Link 1's `p = 1/6` cap-set moment vector `muCap3OrbitSF`
    (`D_cap3 = 1,399,680,000`) satisfies `ShearFourierFeasible n D_cap3 muCap3OrbitSF`! -/
theorem link1_muCap3_shearFourier_feasible_all_n_ge_4 (n : Nat) (hn : 4 ≤ n) :
    ShearFourierFeasible n D_cap3 muCap3OrbitSF ∧
    6 * muCap3OrbitSF 1 = (D_cap3 : Int) := by
  have hq9 : (9 : Int) ≤ (pow3 (n - 2) : Int) := by
    have := pow3_ge_9_of_ge_2 (n - 2) (by omega)
    omega
  let u : Int := (pow3 (n - 2) : Int) - 9
  have hu : 0 ≤ u := by dsimp only [u]; omega
  have hqu : (pow3 (n - 2) : Int) = 9 + u := by dsimp only [u]; omega
  refine ⟨⟨hn, by decide, rfl, ?_, ?_, ?_, ?_⟩, by decide⟩
  · intro t ht
    have hchk : checkAll1 17 (fun i => decide (0 ≤ muCap3OrbitSF i)) = true := by decide
    exact decide_eq_true_eq.mp (checkAll1_spec hchk t ht)
  · intro v
    rw [hqu]
    have hqeq : quadFn 3 (S3_int (9 + u) muCap3OrbitSF) v =
        quadFn 3 (S3_shift 0) v + u * quadFn 3 (S3_shift 1) v +
        (u * u) * quadFn 3 (S3_shift 2) v + (u * u * u) * quadFn 3 (S3_shift 3) v := by
      rw [← quadFn_scale u, ← quadFn_scale (u * u), ← quadFn_scale (u * u * u),
          ← quadFn_add, ← quadFn_add, ← quadFn_add]
      exact quadFn_congr v (fun i j hi hj => S3_int_shift_decomp u i j hi hj)
    rw [hqeq]
    have h0 := quadFn_nonneg_of_scaled_cert chk_S3_0 v
    have h1 := Int.mul_nonneg hu (quadFn_nonneg_of_scaled_cert chk_S3_1 v)
    have h2 := Int.mul_nonneg (Int.mul_nonneg hu hu) (quadFn_nonneg_of_scaled_cert chk_S3_2 v)
    have h3 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hu hu) hu) (quadFn_nonneg_of_scaled_cert chk_S3_3 v)
    omega
  · intro v
    rw [hqu]
    have hqeq : quadFn 12 (M6_int (9 + u) muCap3OrbitSF) v =
        quadFn 12 (M6_shift 0) v + u * quadFn 12 (M6_shift 1) v +
        (u * u) * quadFn 12 (M6_shift 2) v := by
      rw [← quadFn_scale u, ← quadFn_scale (u * u), ← quadFn_add, ← quadFn_add]
      exact quadFn_congr v (fun i j hi hj => M6_int_shift_decomp u i j hi hj)
    rw [hqeq]
    have h0 := quadFn_nonneg_of_scaled_cert chk_M6_0 v
    have h1 := Int.mul_nonneg hu (quadFn_nonneg_of_scaled_cert chk_M6_1 v)
    have h2 := Int.mul_nonneg (Int.mul_nonneg hu hu) (quadFn_nonneg_of_scaled_cert chk_M6_2 v)
    omega
  · intro v
    exact quadFn_nonneg_of_scaled_cert chk_M2 v

end E35AllNClosure
""")

(OUT_ROOT / "E35AllNClosure" / "AllNClosure.lean").write_text("".join(parts), encoding="utf-8")
(OUT_ROOT / "E35AllNClosure.lean").write_text("module\npublic import E35AllNClosure.AllNClosure\n", encoding="utf-8")
(OUT_ROOT / "VerifyAxioms.lean").write_text(
    "module\npublic import E35AllNClosure\n\n"
    "#print axioms E35AllNClosure.link1_muCap3_shearFourier_feasible_all_n_ge_4\n"
    "#print axioms E35AllNClosure.S3_int_shift_decomp\n"
    "#print axioms E35AllNClosure.M6_int_shift_decomp\n",
    encoding="utf-8",
)
(OUT_ROOT / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
(OUT_ROOT / "lakefile.toml").write_text(
    'name = "E35AllNClosure"\nversion = "1.0.0"\n\n[[lean_lib]]\nname = "E35AllNClosure"\n\n[[lean_lib]]\nname = "VerifyAxioms"\n',
    encoding="utf-8",
)
print("Generated E35AllNClosure standalone Lean 4.35.0 package successfully!")
