module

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
    | succ k ih => rw [sumRange_succ]; simp only [sumRange] at ih ⊢; omega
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
  | zero => exact Int.zero_lt_one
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
    · rw [hik]; exact ⟨prodRange k f, rfl⟩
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
    exact sumRange_congr (fun j _ => by grind))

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
    have : (-a) * (x * x + y * y - 2 * (x * y)) = (-a) * (x * x + y * y) + 2 * (a * x * y) := by grind
    omega
  · have hpos : 0 ≤ a := by omega
    have hm := Int.mul_nonneg hpos (by omega : 0 ≤ x * x + y * y + 2 * (x * y))
    have : a * (x * x + y * y + 2 * (x * y)) = a * (x * x + y * y) + 2 * (a * x * y) := by grind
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
      exact sumRange_congr (fun j _ => by by_cases hij : i = j <;> simp [hij] <;> grind))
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
        have h2m : 2 * M i i * (v i * v i) = 2 * (M i i * v i * v i) := by grind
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
    grind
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

structure Poly5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
deriving DecidableEq

def Poly5.eval (p : Poly5) (x : Int) : Int :=
  p.c0 + x * (p.c1 + x * (p.c2 + x * (p.c3 + x * (p.c4 + x * p.c5))))

def Poly5.zero : Poly5 := ⟨0, 0, 0, 0, 0, 0⟩
def Poly5.const (c : Int) : Poly5 := ⟨c, 0, 0, 0, 0, 0⟩
def Poly5.add (p q : Poly5) : Poly5 :=
  ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3, p.c4 + q.c4, p.c5 + q.c5⟩
def Poly5.scale (s : Int) (p : Poly5) : Poly5 :=
  ⟨s * p.c0, s * p.c1, s * p.c2, s * p.c3, s * p.c4, s * p.c5⟩
def Poly5.mulX (p : Poly5) : Poly5 :=
  ⟨0, p.c0, p.c1, p.c2, p.c3, p.c4⟩
def Poly5.mulLinear (a b : Int) (p : Poly5) : Poly5 :=
  Poly5.add (Poly5.scale a p) (Poly5.scale b (Poly5.mulX p))

theorem Poly5.eval_zero (x : Int) : Poly5.zero.eval x = 0 := by simp [Poly5.eval, Poly5.zero]
theorem Poly5.eval_const (c x : Int) : (Poly5.const c).eval x = c := by simp [Poly5.eval, Poly5.const]

theorem Poly5.eval_add (p q : Poly5) (x : Int) :
    (Poly5.add p q).eval x = p.eval x + q.eval x := by
  unfold Poly5.eval Poly5.add
  simp only [Int.mul_add]; omega

theorem Poly5.eval_scale (s : Int) (p : Poly5) (x : Int) :
    (Poly5.scale s p).eval x = s * p.eval x := by
  unfold Poly5.eval Poly5.scale
  have h : ∀ a b : Int, s * a + x * (s * b) = s * (a + x * b) := fun a b => by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm x s, Int.mul_assoc]
  rw [h p.c4 p.c5, h p.c3 _, h p.c2 _, h p.c1 _, h p.c0 _]

theorem Poly5.eval_mulX (p : Poly5) (hp : p.c5 = 0) (x : Int) :
    (Poly5.mulX p).eval x = x * p.eval x := by
  unfold Poly5.eval Poly5.mulX
  rw [hp]; simp

theorem Poly5.eval_mulLinear (a b : Int) (p : Poly5) (hp : p.c5 = 0) (x : Int) :
    (Poly5.mulLinear a b p).eval x = (a + b * x) * p.eval x := by
  unfold Poly5.mulLinear
  rw [Poly5.eval_add, Poly5.eval_scale, Poly5.eval_scale, Poly5.eval_mulX p hp,
      Int.add_mul, Int.mul_assoc]

def A6r4 (t i j : Nat) : Int :=
  match t with
  | 2 => match i with
    | 0 => match j with | 0 => 4 | _ => 0
    | _ => 0
  | 3 => match i with
    | 0 => match j with | 0 => -4 | 1 => -4 | 3 => 2 | _ => 0
    | 1 => match j with | 0 => 8 | 1 => 4 | _ => 0
    | 2 => match j with | 0 => 2 | 2 => 4 | _ => 0
    | 3 => match j with | 0 => -4 | 3 => 4 | _ => 0
    | 4 => match j with | 0 => -4 | 4 => 4 | _ => 0
    | 5 => match j with | 0 => -6 | 5 => 4 | _ => 0
    | _ => 0
  | 4 => match i with
    | 0 => match j with | 0 => -4 | 1 => -5 | 3 => 1 | _ => 0
    | 1 => match j with | 0 => 10 | 1 => 8 | 3 => -4 | _ => 0
    | 2 => match j with | 0 => 4 | 2 => -4 | 4 => -4 | 5 => -2 | _ => 0
    | 3 => match j with | 0 => -2 | 1 => -4 | 3 => 8 | _ => 0
    | 4 => match j with | 0 => 4 | 2 => -4 | 4 => -4 | 5 => -2 | _ => 0
    | 5 => match j with | 0 => 6 | 2 => -6 | 4 => -6 | _ => 0
    | _ => 0
  | 5 => match i with
    | 0 => match j with | 1 => 9 | _ => 0
    | 1 => match j with | 0 => -18 | 1 => -36 | _ => 0
    | 2 => match j with | 1 => -2 | 2 => -4 | 3 => 4 | 4 => 2 | 5 => -2 | _ => 0
    | 3 => match j with | 3 => -36 | _ => 0
    | 4 => match j with | 1 => 4 | 2 => 2 | 3 => -2 | 4 => -4 | 5 => -2 | _ => 0
    | 5 => match j with | 1 => 6 | 2 => -6 | 3 => 6 | 4 => -6 | 5 => -12 | _ => 0
    | _ => 0
  | 6 => match i with
    | 0 => match j with | 1 => 9 | 3 => -18 | _ => 0
    | 1 => match j with | 0 => -18 | 1 => -90 | 3 => 18 | _ => 0
    | 2 => match j with | 1 => -4 | 2 => -8 | 3 => -1 | 4 => 10 | 5 => 8 | _ => 0
    | 3 => match j with | 0 => 36 | 1 => 18 | 3 => -90 | _ => 0
    | 4 => match j with | 1 => -1 | 2 => 10 | 3 => -4 | 4 => -8 | 5 => 8 | _ => 0
    | 5 => match j with | 1 => -6 | 2 => 24 | 3 => -6 | 4 => 24 | 5 => 12 | _ => 0
    | _ => 0
  | 7 => match i with
    | 0 => match j with | 3 => 9 | _ => 0
    | 1 => match j with | 1 => -36 | 3 => -45 | _ => 0
    | 2 => match j with | 1 => -3 | 2 => 12 | 3 => -3 | _ => 0
    | 3 => match j with | 0 => -18 | 1 => -45 | 3 => -36 | _ => 0
    | 4 => match j with | 1 => -3 | 3 => -3 | 4 => 12 | _ => 0
    | 5 => match j with | 1 => -9 | 3 => -9 | _ => 0
    | _ => 0
  | 8 => match i with
    | 1 => match j with | 1 => 162 | 3 => 81 | _ => 0
    | 3 => match j with | 1 => 81 | 3 => 162 | _ => 0
    | _ => 0
  | 9 => match i with
    | 1 => match j with | 1 => 72 | 3 => 72 | _ => 0
    | 2 => match j with | 1 => 7 | 2 => -4 | 3 => 4 | 4 => 8 | 5 => -8 | _ => 0
    | 3 => match j with | 1 => 72 | 3 => 72 | _ => 0
    | 4 => match j with | 1 => 4 | 2 => 8 | 3 => 7 | 4 => -4 | 5 => -8 | _ => 0
    | 5 => match j with | 1 => -12 | 2 => -24 | 3 => -12 | 4 => -24 | 5 => -12 | _ => 0
    | _ => 0
  | 10 => match i with
    | 1 => match j with | 1 => -36 | 3 => 54 | _ => 0
    | 2 => match j with | 4 => -6 | 5 => 6 | _ => 0
    | 3 => match j with | 1 => 54 | 3 => -36 | _ => 0
    | 4 => match j with | 2 => -6 | 5 => 6 | _ => 0
    | 5 => match j with | 1 => 18 | 2 => 18 | 3 => 18 | 4 => 18 | _ => 0
    | _ => 0
  | 11 => match i with
    | 1 => match j with | 3 => 18 | _ => 0
    | 2 => match j with | 3 => -3 | 4 => -6 | _ => 0
    | 3 => match j with | 1 => 18 | _ => 0
    | 4 => match j with | 1 => -3 | 2 => -6 | _ => 0
    | _ => 0
  | 12 => match i with
    | 1 => match j with | 3 => -486 | _ => 0
    | 3 => match j with | 1 => -486 | _ => 0
    | _ => 0
  | 13 => match i with
    | 1 => match j with | 1 => -162 | 3 => 162 | _ => 0
    | 3 => match j with | 1 => 162 | 3 => -162 | _ => 0
    | _ => 0
  | 15 => match i with
    | 1 => match j with | 1 => 162 | 3 => 81 | _ => 0
    | 3 => match j with | 1 => 81 | 3 => 162 | _ => 0
    | _ => 0
  | _ => 0

def A6i4 (t i j : Nat) : Int :=
  match t with
  | 3 => match i with
    | 0 => match j with | 3 => -2 | _ => 0
    | 2 => match j with | 0 => 2 | _ => 0
    | 3 => match j with | 0 => -4 | _ => 0
    | 5 => match j with | 0 => 6 | _ => 0
    | _ => 0
  | 4 => match i with
    | 0 => match j with | 1 => -1 | 3 => -3 | _ => 0
    | 1 => match j with | 0 => -2 | 3 => 8 | _ => 0
    | 2 => match j with | 0 => -4 | 5 => -2 | _ => 0
    | 3 => match j with | 0 => -6 | 1 => -8 | _ => 0
    | 4 => match j with | 0 => -4 | 5 => 2 | _ => 0
    | 5 => match j with | 0 => -6 | 2 => 6 | 4 => -6 | _ => 0
    | _ => 0
  | 5 => match i with
    | 0 => match j with | 1 => 3 | 3 => 6 | _ => 0
    | 1 => match j with | 0 => 6 | 3 => -12 | _ => 0
    | 2 => match j with | 1 => -2 | 4 => 2 | 5 => 2 | _ => 0
    | 3 => match j with | 0 => 12 | 1 => 12 | _ => 0
    | 4 => match j with | 2 => -2 | 3 => 2 | 5 => -2 | _ => 0
    | 5 => match j with | 1 => -6 | 2 => -6 | 3 => 6 | 4 => 6 | _ => 0
    | _ => 0
  | 6 => match i with
    | 0 => match j with | 1 => -9 | _ => 0
    | 1 => match j with | 0 => -18 | 3 => -54 | _ => 0
    | 2 => match j with | 1 => 2 | 3 => -7 | 4 => -10 | 5 => -4 | _ => 0
    | 3 => match j with | 1 => 54 | _ => 0
    | 4 => match j with | 1 => 7 | 2 => 10 | 3 => -2 | 5 => 4 | _ => 0
    | 5 => match j with | 2 => 12 | 4 => -12 | _ => 0
    | _ => 0
  | 7 => match i with
    | 0 => match j with | 1 => 6 | 3 => 3 | _ => 0
    | 1 => match j with | 0 => 12 | 3 => -21 | _ => 0
    | 2 => match j with | 1 => 3 | 3 => 5 | 4 => 4 | 5 => 4 | _ => 0
    | 3 => match j with | 0 => 6 | 1 => 21 | _ => 0
    | 4 => match j with | 1 => -5 | 2 => -4 | 3 => -3 | 5 => -4 | _ => 0
    | 5 => match j with | 1 => 3 | 2 => -12 | 3 => -3 | 4 => 12 | _ => 0
    | _ => 0
  | 8 => match i with
    | 1 => match j with | 3 => 81 | _ => 0
    | 3 => match j with | 1 => -81 | _ => 0
    | _ => 0
  | 9 => match i with
    | 1 => match j with | 3 => -72 | _ => 0
    | 2 => match j with | 1 => 1 | 3 => -4 | 4 => -12 | _ => 0
    | 3 => match j with | 1 => 72 | _ => 0
    | 4 => match j with | 1 => 4 | 2 => 12 | 3 => -1 | _ => 0
    | 5 => match j with | 1 => 6 | 3 => -6 | _ => 0
    | _ => 0
  | 10 => match i with
    | 1 => match j with | 3 => 18 | _ => 0
    | 2 => match j with | 3 => 4 | 4 => 2 | 5 => 2 | _ => 0
    | 3 => match j with | 1 => -18 | _ => 0
    | 4 => match j with | 1 => -4 | 2 => -2 | 5 => -2 | _ => 0
    | 5 => match j with | 1 => 6 | 2 => -6 | 3 => -6 | 4 => 6 | _ => 0
    | _ => 0
  | 11 => match i with
    | 2 => match j with | 3 => -3 | 4 => 6 | _ => 0
    | 4 => match j with | 1 => 3 | 2 => -6 | _ => 0
    | _ => 0
  | 13 => match i with
    | 1 => match j with | 3 => 162 | _ => 0
    | 3 => match j with | 1 => -162 | _ => 0
    | _ => 0
  | 15 => match i with
    | 1 => match j with | 3 => -81 | _ => 0
    | 3 => match j with | 1 => 81 | _ => 0
    | _ => 0
  | _ => 0

def B6r4 (t i j : Nat) : Int :=
  match t with
  | 3 => match i with
    | 0 => match j with | 1 => 4 | 2 => 2 | 3 => -2 | 4 => -4 | 5 => -2 | _ => 0
    | _ => 0
  | 4 => match i with
    | 0 => match j with | 1 => 5 | 2 => 4 | 3 => -1 | 4 => 4 | 5 => 2 | _ => 0
    | _ => 0
  | 5 => match i with
    | 0 => match j with | 1 => -9 | _ => 0
    | 1 => match j with | 1 => 8 | 2 => 4 | 3 => -4 | 4 => -8 | 5 => -4 | _ => 0
    | 2 => match j with | 1 => 2 | 2 => 4 | 3 => -4 | 4 => -2 | 5 => 2 | _ => 0
    | 3 => match j with | 1 => -4 | 2 => -8 | 3 => 8 | 4 => 4 | 5 => -4 | _ => 0
    | 4 => match j with | 1 => -4 | 2 => -2 | 3 => 2 | 4 => 4 | 5 => 2 | _ => 0
    | 5 => match j with | 1 => -6 | 2 => 6 | 3 => -6 | 4 => 6 | 5 => 12 | _ => 0
    | _ => 0
  | 6 => match i with
    | 0 => match j with | 1 => -9 | 3 => 18 | _ => 0
    | 1 => match j with | 1 => 34 | 2 => 8 | 3 => 4 | 4 => 2 | 5 => 4 | _ => 0
    | 2 => match j with | 1 => 4 | 2 => 8 | 3 => 1 | 4 => -10 | 5 => -8 | _ => 0
    | 3 => match j with | 1 => 4 | 2 => 2 | 3 => 34 | 4 => 8 | 5 => 4 | _ => 0
    | 4 => match j with | 1 => 1 | 2 => -10 | 3 => 4 | 4 => 8 | 5 => -8 | _ => 0
    | 5 => match j with | 1 => 6 | 2 => -24 | 3 => 6 | 4 => -24 | 5 => -12 | _ => 0
    | _ => 0
  | 7 => match i with
    | 0 => match j with | 3 => -9 | _ => 0
    | 1 => match j with | 1 => 12 | 2 => 6 | 3 => 15 | 4 => 6 | 5 => 6 | _ => 0
    | 2 => match j with | 1 => 3 | 2 => -12 | 3 => 3 | _ => 0
    | 3 => match j with | 1 => 15 | 2 => 6 | 3 => 12 | 4 => 6 | 5 => 6 | _ => 0
    | 4 => match j with | 1 => 3 | 3 => 3 | 4 => -12 | _ => 0
    | 5 => match j with | 1 => 9 | 3 => 9 | _ => 0
    | _ => 0
  | 8 => match i with
    | 1 => match j with | 1 => -54 | 3 => -27 | _ => 0
    | 3 => match j with | 1 => -27 | 3 => -54 | _ => 0
    | _ => 0
  | 9 => match i with
    | 1 => match j with | 1 => -28 | 2 => -14 | 3 => -28 | 4 => -8 | 5 => 8 | _ => 0
    | 2 => match j with | 1 => -7 | 2 => 4 | 3 => -4 | 4 => -8 | 5 => 8 | _ => 0
    | 3 => match j with | 1 => -28 | 2 => -8 | 3 => -28 | 4 => -14 | 5 => 8 | _ => 0
    | 4 => match j with | 1 => -4 | 2 => -8 | 3 => -7 | 4 => 4 | 5 => 8 | _ => 0
    | 5 => match j with | 1 => 12 | 2 => 24 | 3 => 12 | 4 => 24 | 5 => 12 | _ => 0
    | _ => 0
  | 10 => match i with
    | 1 => match j with | 3 => -12 | 5 => -12 | _ => 0
    | 2 => match j with | 4 => 6 | 5 => -6 | _ => 0
    | 3 => match j with | 1 => -12 | 5 => -12 | _ => 0
    | 4 => match j with | 2 => 6 | 5 => -6 | _ => 0
    | 5 => match j with | 1 => -18 | 2 => -18 | 3 => -18 | 4 => -18 | _ => 0
    | _ => 0
  | 11 => match i with
    | 1 => match j with | 3 => -6 | 4 => 6 | _ => 0
    | 2 => match j with | 3 => 3 | 4 => 6 | _ => 0
    | 3 => match j with | 1 => -6 | 2 => 6 | _ => 0
    | 4 => match j with | 1 => 3 | 2 => 6 | _ => 0
    | _ => 0
  | 12 => match i with
    | 1 => match j with | 3 => 162 | _ => 0
    | 3 => match j with | 1 => 162 | _ => 0
    | _ => 0
  | 13 => match i with
    | 1 => match j with | 1 => 54 | 3 => -54 | _ => 0
    | 3 => match j with | 1 => -54 | 3 => 54 | _ => 0
    | _ => 0
  | 15 => match i with
    | 1 => match j with | 1 => -54 | 3 => -27 | _ => 0
    | 3 => match j with | 1 => -27 | 3 => -54 | _ => 0
    | _ => 0
  | _ => 0

def B6i4 (t i j : Nat) : Int :=
  match t with
  | 3 => match i with
    | 0 => match j with | 2 => -2 | 3 => 2 | 5 => -2 | _ => 0
    | _ => 0
  | 4 => match i with
    | 0 => match j with | 1 => 1 | 2 => 4 | 3 => 3 | 4 => 4 | 5 => 2 | _ => 0
    | _ => 0
  | 5 => match i with
    | 0 => match j with | 1 => -3 | 3 => -6 | _ => 0
    | 1 => match j with | 2 => -4 | 3 => 4 | 5 => -4 | _ => 0
    | 2 => match j with | 1 => 2 | 4 => -2 | 5 => -2 | _ => 0
    | 3 => match j with | 1 => -4 | 4 => 4 | 5 => 4 | _ => 0
    | 4 => match j with | 2 => 2 | 3 => -2 | 5 => 2 | _ => 0
    | 5 => match j with | 1 => 6 | 2 => 6 | 3 => -6 | 4 => -6 | _ => 0
    | _ => 0
  | 6 => match i with
    | 0 => match j with | 1 => 9 | _ => 0
    | 1 => match j with | 2 => 4 | 3 => 12 | 4 => 14 | _ => 0
    | 2 => match j with | 1 => -2 | 3 => 7 | 4 => 10 | 5 => 4 | _ => 0
    | 3 => match j with | 1 => -12 | 2 => -14 | 4 => -4 | _ => 0
    | 4 => match j with | 1 => -7 | 2 => -10 | 3 => 2 | 5 => -4 | _ => 0
    | 5 => match j with | 2 => -12 | 4 => 12 | _ => 0
    | _ => 0
  | 7 => match i with
    | 0 => match j with | 1 => -6 | 3 => -3 | _ => 0
    | 1 => match j with | 2 => 6 | 3 => 7 | 4 => -10 | 5 => 2 | _ => 0
    | 2 => match j with | 1 => -3 | 3 => -5 | 4 => -4 | 5 => -4 | _ => 0
    | 3 => match j with | 1 => -7 | 2 => 10 | 4 => -6 | 5 => -2 | _ => 0
    | 4 => match j with | 1 => 5 | 2 => 4 | 3 => 3 | 5 => 4 | _ => 0
    | 5 => match j with | 1 => -3 | 2 => 12 | 3 => 3 | 4 => -12 | _ => 0
    | _ => 0
  | 8 => match i with
    | 1 => match j with | 3 => -27 | _ => 0
    | 3 => match j with | 1 => 27 | _ => 0
    | _ => 0
  | 9 => match i with
    | 1 => match j with | 2 => 2 | 3 => 20 | 4 => 8 | 5 => 4 | _ => 0
    | 2 => match j with | 1 => -1 | 3 => 4 | 4 => 12 | _ => 0
    | 3 => match j with | 1 => -20 | 2 => -8 | 4 => -2 | 5 => -4 | _ => 0
    | 4 => match j with | 1 => -4 | 2 => -12 | 3 => 1 | _ => 0
    | 5 => match j with | 1 => -6 | 3 => 6 | _ => 0
    | _ => 0
  | 10 => match i with
    | 1 => match j with | 3 => -4 | 4 => -8 | 5 => 4 | _ => 0
    | 2 => match j with | 3 => -4 | 4 => -2 | 5 => -2 | _ => 0
    | 3 => match j with | 1 => 4 | 2 => 8 | 5 => -4 | _ => 0
    | 4 => match j with | 1 => 4 | 2 => 2 | 5 => 2 | _ => 0
    | 5 => match j with | 1 => -6 | 2 => 6 | 3 => 6 | 4 => -6 | _ => 0
    | _ => 0
  | 11 => match i with
    | 1 => match j with | 4 => 6 | _ => 0
    | 2 => match j with | 3 => 3 | 4 => -6 | _ => 0
    | 3 => match j with | 2 => -6 | _ => 0
    | 4 => match j with | 1 => -3 | 2 => 6 | _ => 0
    | _ => 0
  | 13 => match i with
    | 1 => match j with | 3 => -54 | _ => 0
    | 3 => match j with | 1 => 54 | _ => 0
    | _ => 0
  | 15 => match i with
    | 1 => match j with | 3 => 27 | _ => 0
    | 3 => match j with | 1 => -27 | _ => 0
    | _ => 0
  | _ => 0

def Q2r4 (t i j : Nat) : Int :=
  match t with
  | 3 => match i with
    | 0 => match j with | 0 => 4 | _ => 0
    | 1 => match j with | 1 => 4 | _ => 0
    | _ => 0
  | 4 => match i with
    | 0 => match j with | 0 => 8 | 1 => -4 | _ => 0
    | 1 => match j with | 0 => -4 | 1 => 8 | _ => 0
    | _ => 0
  | 5 => match i with
    | 0 => match j with | 0 => -28 | 1 => -4 | _ => 0
    | 1 => match j with | 0 => -4 | 1 => -28 | _ => 0
    | _ => 0
  | 6 => match i with
    | 0 => match j with | 0 => -56 | 1 => 22 | _ => 0
    | 1 => match j with | 0 => 22 | 1 => -56 | _ => 0
    | _ => 0
  | 7 => match i with
    | 0 => match j with | 0 => -24 | 1 => -30 | _ => 0
    | 1 => match j with | 0 => -30 | 1 => -24 | _ => 0
    | _ => 0
  | 8 => match i with
    | 0 => match j with | 0 => 108 | 1 => 54 | _ => 0
    | 1 => match j with | 0 => 54 | 1 => 108 | _ => 0
    | _ => 0
  | 9 => match i with
    | 0 => match j with | 0 => 44 | 1 => 44 | _ => 0
    | 1 => match j with | 0 => 44 | 1 => 44 | _ => 0
    | _ => 0
  | 10 => match i with
    | 0 => match j with | 0 => -36 | 1 => 42 | _ => 0
    | 1 => match j with | 0 => 42 | 1 => -36 | _ => 0
    | _ => 0
  | 11 => match i with
    | 0 => match j with | 1 => 12 | _ => 0
    | 1 => match j with | 0 => 12 | _ => 0
    | _ => 0
  | 12 => match i with
    | 0 => match j with | 1 => -324 | _ => 0
    | 1 => match j with | 0 => -324 | _ => 0
    | _ => 0
  | 13 => match i with
    | 0 => match j with | 0 => -108 | 1 => 108 | _ => 0
    | 1 => match j with | 0 => 108 | 1 => -108 | _ => 0
    | _ => 0
  | 15 => match i with
    | 0 => match j with | 0 => 108 | 1 => 54 | _ => 0
    | 1 => match j with | 0 => 54 | 1 => 108 | _ => 0
    | _ => 0
  | _ => 0

def Q2i4 (t i j : Nat) : Int :=
  match t with
  | 4 => match i with
    | 0 => match j with | 1 => 8 | _ => 0
    | 1 => match j with | 0 => -8 | _ => 0
    | _ => 0
  | 5 => match i with
    | 0 => match j with | 1 => -8 | _ => 0
    | 1 => match j with | 0 => 8 | _ => 0
    | _ => 0
  | 6 => match i with
    | 0 => match j with | 1 => -42 | _ => 0
    | 1 => match j with | 0 => 42 | _ => 0
    | _ => 0
  | 7 => match i with
    | 0 => match j with | 1 => -14 | _ => 0
    | 1 => match j with | 0 => 14 | _ => 0
    | _ => 0
  | 8 => match i with
    | 0 => match j with | 1 => 54 | _ => 0
    | 1 => match j with | 0 => -54 | _ => 0
    | _ => 0
  | 9 => match i with
    | 0 => match j with | 1 => -52 | _ => 0
    | 1 => match j with | 0 => 52 | _ => 0
    | _ => 0
  | 10 => match i with
    | 0 => match j with | 1 => 14 | _ => 0
    | 1 => match j with | 0 => -14 | _ => 0
    | _ => 0
  | 13 => match i with
    | 0 => match j with | 1 => 108 | _ => 0
    | 1 => match j with | 0 => -108 | _ => 0
    | _ => 0
  | 15 => match i with
    | 0 => match j with | 1 => -54 | _ => 0
    | 1 => match j with | 0 => 54 | _ => 0
    | _ => 0
  | _ => 0

/-! ## Section 3. Exact Integer Polynomial Realified Moment Blocks `S3_int`, `M6_int`, `M2_int` -/

/-- Exact `Poly5` representation (degree `<= 3` in `q`) of `S3_basis q t i j`. -/
def S3_poly (t i j : Nat) : Poly5 :=
  match t with
  | 0 => if i = 0 ∧ j = 0 then ⟨0, 0, 0, 2916, 0, 0⟩ else Poly5.zero
  | 1 =>
    match i, j with
    | 0, 1 | 1, 0 => ⟨0, 0, 0, 2916, 0, 0⟩
    | 1, 1 => ⟨0, 0, 324, 0, 0, 0⟩
    | _, _ => Poly5.zero
  | 2 =>
    match i, j with
    | 0, 2 | 2, 0 => ⟨0, 0, -162, 1458, 0, 0⟩
    | 1, 1 => ⟨0, 0, -324, 2916, 0, 0⟩
    | 1, 2 | 2, 1 => ⟨0, -36, 324, 0, 0, 0⟩
    | 2, 2 => ⟨-2, 18, 0, 0, 0, 0⟩
    | _, _ => Poly5.zero
  | 3 =>
    match i, j with
    | 1, 2 | 2, 1 => ⟨0, 54, -648, 1458, 0, 0⟩
    | 2, 2 => ⟨12, -144, 324, 0, 0, 0⟩
    | _, _ => Poly5.zero
  | 4 => if i = 2 ∧ j = 2 then ⟨9, -108, 243, 0, 0, 0⟩ else Poly5.zero
  | 5 => if i = 2 ∧ j = 2 then ⟨-27, 351, -1053, 729, 0, 0⟩ else Poly5.zero
  | _ => Poly5.zero

def Q6r_poly (t i j : Nat) : Poly5 :=
  let c0 : Int := match i with | 1 | 3 => -3 | _ => 0
  let c1 : Int := match i with | 0 | 2 | 4 => 6 | 1 | 3 => 3 | 5 => 2 | _ => 0
  let a0 : Int := if j = 0 then 0 else A6r4 t i j
  let a1 : Int := if j = 0 then A6r4 t i j else B6r4 t i j
  ⟨c0 * a0, c0 * a1 + c1 * a0, c1 * a1, 0, 0, 0⟩

def Q6i_poly (t i j : Nat) : Poly5 :=
  let c0 : Int := match i with | 1 | 3 => -3 | _ => 0
  let c1 : Int := match i with | 0 | 2 | 4 => 6 | 1 | 3 => 3 | 5 => 2 | _ => 0
  let a0 : Int := if j = 0 then 0 else A6i4 t i j
  let a1 : Int := if j = 0 then A6i4 t i j else B6i4 t i j
  ⟨c0 * a0, c0 * a1 + c1 * a0, c1 * a1, 0, 0, 0⟩

def M6_poly (t i j : Nat) : Poly5 :=
  if i < 6 then
    if j < 6 then Poly5.scale 3 (Q6r_poly t i j)
    else Poly5.scale (-3) (Q6i_poly t i (j - 6))
  else
    if j < 6 then Poly5.scale 3 (Q6i_poly t (i - 6) j)
    else Q6r_poly t (i - 6) (j - 6)

def M2_basis (t i j : Nat) : Int :=
  if i < 2 then
    if j < 2 then 3 * Q2r4 t i j else -3 * Q2i4 t i (j - 2)
  else
    if j < 2 then 3 * Q2i4 t (i - 2) j else Q2r4 t (i - 2) (j - 2)

def S3_basis (q : Int) (t i j : Nat) : Int := (S3_poly t i j).eval q
def M6_basis (q : Int) (t i j : Nat) : Int := (M6_poly t i j).eval q

def S3_int (q : Int) (y : Nat → Int) (i j : Nat) : Int :=
  sumRange 17 (fun t => y t * S3_basis q t i j)

def M6_int (q : Int) (y : Nat → Int) (i j : Nat) : Int :=
  sumRange 17 (fun t => y t * M6_basis q t i j)

def M2_int (y : Nat → Int) (i j : Nat) : Int :=
  sumRange 17 (fun t => y t * M2_basis t i j)

/-- Exact verbatim Shear-Fourier Degree-6 feasibility predicate (`Lasserre3CapSetUpper.lean`). -/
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

private def S3_0_sc : Nat → Int | 0 => 1 | 1 => 6 | 2 => 64 | _ => 1
private def S3_0_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 3099363912000 | 1 => 516560652000 | 2 => 43516075257 | _ => 0
  | 1 => match j with | 0 => 516560652000 | 1 => 93409442514 | 2 => 8268000480 | _ => 0
  | 2 => match j with | 0 => 43516075257 | 1 => 8268000480 | 2 => 768002276 | _ => 0
  | _ => 0
private def S3_0_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 1758553 | 1 => 1762452 | 2 => 1583705 | _ => 0
  | 1 => match j with | 1 => 499648 | 2 => 767958 | _ => 0
  | 2 => match j with | 2 => 202484 | _ => 0
  | _ => 0
private def S3_0_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 6855258191 | 1 => -1339956 | 2 => -362417 | _ => 0
  | 1 => match j with | 0 => -1339956 | 1 => 6854754296 | 2 => -539124 | _ => 0
  | 2 => match j with | 0 => -362417 | 1 => -539124 | 2 => 6856535451 | _ => 0
  | _ => 0
private theorem chk_S3_0 :
    verifyScaledCholeskyDD 3 960 1 S3_0_sc (S3_shift 0) S3_0_Ms S3_0_U S3_0_Del = true := by decide

private def S3_1_sc : Nat → Int | 0 => 1 | 1 => 6 | 2 => 65 | _ => 1
private def S3_1_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 9183300480000 | 1 => 1530550080000 | 2 => 129473754777 | _ => 0
  | 1 => match j with | 0 => 1530550080000 | 1 => 271544629554 | 2 => 23811905840 | _ => 0
  | 2 => match j with | 0 => 129473754777 | 1 => 23811905840 | 2 => 2161269196 | _ => 0
  | _ => 0
private def S3_1_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 3027964 | 1 => 3032830 | 2 => 2779357 | _ => 0
  | 1 => match j with | 1 => 750210 | 2 => 1142780 | _ => 0
  | 2 => match j with | 2 => 293011 | _ => 0
  | _ => 0
private def S3_1_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 14734494704 | 1 => 421880 | 2 => 1121357 | _ => 0
  | 1 => match j with | 0 => 421880 | 1 => 14733810944 | 2 => 1003490 | _ => 0
  | 2 => match j with | 0 => 1121357 | 1 => 1003490 | 2 => 14735445130 | _ => 0
  | _ => 0
private theorem chk_S3_1 :
    verifyScaledCholeskyDD 3 108 1 S3_1_sc (S3_shift 1) S3_1_Ms S3_1_U S3_1_Del = true := by decide

private def S3_2_sc : Nat → Int | 0 => 1 | 1 => 6 | 2 => 67 | _ => 1
private def S3_2_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 226748160000 | 1 => 37791360000 | 2 => 3210147908 | _ => 0
  | 1 => match j with | 0 => 37791360000 | 1 => 6575815816 | 2 => 570769954 | _ => 0
  | 2 => match j with | 0 => 3210147908 | 1 => 570769954 | 2 => 50533593 | _ => 0
  | _ => 0
private def S3_2_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 475928 | 1 => 476433 | 2 => 451917 | _ => 0
  | 1 => match j with | 1 => 97469 | 2 => 145086 | _ => 0
  | 2 => match j with | 2 => 36418 | _ => 0
  | _ => 0
private def S3_2_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 240698816 | 1 => 355176 | 2 => -44140 | _ => 0
  | 1 => match j with | 0 => 355176 | 1 => 240759926 | 2 => -37887 | _ => 0
  | 2 => match j with | 0 => -44140 | 1 => -37887 | 2 => 240105968 | _ => 0
  | _ => 0
private theorem chk_S3_2 :
    verifyScaledCholeskyDD 3 486 1 S3_2_sc (S3_shift 2) S3_2_Ms S3_2_U S3_2_Del = true := by decide

private def S3_3_sc : Nat → Int | 0 => 1 | 1 => 6 | 2 => 69 | _ => 1
private def S3_3_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 466560000 | 1 => 77760000 | 2 => 6632537 | _ => 0
  | 1 => match j with | 0 => 77760000 | 1 => 13265074 | 2 => 1138577 | _ => 0
  | 2 => match j with | 0 => 6632537 | 1 => 1138577 | 2 => 98137 | _ => 0
  | _ => 0
private def S3_3_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 21596 | 1 => 21604 | 2 => 21191 | _ => 0
  | 1 => match j with | 1 => 3262 | 2 => 4156 | _ => 0
  | 2 => match j with | 2 => 846 | _ => 0
  | _ => 0
private def S3_3_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 172784 | 1 => 16 | 2 => 4217 | _ => 0
  | 1 => match j with | 0 => 16 | 1 => 169204 | 2 => 3642 | _ => 0
  | 2 => match j with | 0 => 4217 | 1 => 3642 | 2 => 183724 | _ => 0
  | _ => 0
private theorem chk_S3_3 :
    verifyScaledCholeskyDD 3 8748 1 S3_3_sc (S3_shift 3) S3_3_Ms S3_3_U S3_3_Del = true := by decide

private def M6_0_sc : Nat → Int | 0 => 1 | 1 => 6 | 2 => 4 | 3 => 6 | 4 => 4 | 5 => 5 | 6 => 2 | 7 => 10 | 8 => 7 | 9 => 10 | 10 => 7 | 11 => 9 | _ => 1
private def M6_0_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 2534589630 | 1 => 405103464 | 2 => 412149141 | 3 => -211969764 | 4 => -417873492 | 5 => -208936746 | 7 => 6278688 | 8 => 141199281 | 9 => -199412388 | 10 => -135474930 | 11 => 208936746 | _ => 0
  | 1 => match j with | 0 => 405103464 | 1 => 76410456 | 2 => 65762928 | 3 => -37061124 | 4 => -68595012 | 5 => -29134728 | 6 => -6278688 | 8 => 21414456 | 9 => -31800828 | 10 => -22280724 | 11 => 33623856 | _ => 0
  | 2 => match j with | 0 => 412149141 | 1 => 65762928 | 2 => 137933172 | 3 => -68595012 | 4 => -95673690 | 5 => -9226737 | 6 => -141199281 | 7 => -21414456 | 9 => -22280724 | 10 => 5929416 | 11 => 45685377 | _ => 0
  | 3 => match j with | 0 => -211969764 | 1 => -37061124 | 2 => -68595012 | 3 => 76410456 | 4 => 65762928 | 5 => -29134728 | 6 => 199412388 | 7 => 31800828 | 8 => 22280724 | 10 => -21414456 | 11 => -33623856 | _ => 0
  | 4 => match j with | 0 => -417873492 | 1 => -68595012 | 2 => -95673690 | 3 => 65762928 | 4 => 137933172 | 5 => -9226737 | 6 => 135474930 | 7 => 22280724 | 8 => -5929416 | 9 => 21414456 | 11 => -45685377 | _ => 0
  | 5 => match j with | 0 => -208936746 | 1 => -29134728 | 2 => -9226737 | 3 => -29134728 | 4 => -9226737 | 5 => 88587522 | 6 => -208936746 | 7 => -33623856 | 8 => -45685377 | 9 => 33623856 | 10 => 45685377 | _ => 0
  | 6 => match j with | 1 => -6278688 | 2 => -141199281 | 3 => 199412388 | 4 => 135474930 | 5 => -208936746 | 6 => 844863210 | 7 => 135034488 | 8 => 137383047 | 9 => -70656588 | 10 => -139291164 | 11 => -69645582 | _ => 0
  | 7 => match j with | 0 => 6278688 | 2 => -21414456 | 3 => 31800828 | 4 => 22280724 | 5 => -33623856 | 6 => 135034488 | 7 => 25470152 | 8 => 21920976 | 9 => -12353708 | 10 => -22865004 | 11 => -9711576 | _ => 0
  | 8 => match j with | 0 => 141199281 | 1 => 21414456 | 3 => 22280724 | 4 => -5929416 | 5 => -45685377 | 6 => 137383047 | 7 => 21920976 | 8 => 45977724 | 9 => -22865004 | 10 => -31891230 | 11 => -3075579 | _ => 0
  | 9 => match j with | 0 => -199412388 | 1 => -31800828 | 2 => -22280724 | 4 => 21414456 | 5 => 33623856 | 6 => -70656588 | 7 => -12353708 | 8 => -22865004 | 9 => 25470152 | 10 => 21920976 | 11 => -9711576 | _ => 0
  | 10 => match j with | 0 => -135474930 | 1 => -22280724 | 2 => 5929416 | 3 => -21414456 | 5 => 45685377 | 6 => -139291164 | 7 => -22865004 | 8 => -31891230 | 9 => 21920976 | 10 => 45977724 | 11 => -3075579 | _ => 0
  | 11 => match j with | 0 => 208936746 | 1 => 33623856 | 2 => 45685377 | 3 => -33623856 | 4 => -45685377 | 6 => -69645582 | 7 => -9711576 | 8 => -3075579 | 9 => -9711576 | 10 => -3075579 | 11 => 29529174 | _ => 0
  | _ => 0
private def M6_0_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 50003 | 1 => 48609 | 2 => 32970 | 3 => -25435 | 4 => -33428 | 5 => -20892 | 7 => 1256 | 8 => 19767 | 9 => -39880 | 10 => -18965 | 11 => 37606 | _ => 0
  | 1 => match j with | 1 => 18805 | 2 => -1294 | 3 => -5202 | 4 => -1137 | 5 => 7526 | 6 => -4007 | 7 => -3246 | 8 => -3267 | 9 => 1621 | 10 => -739 | 11 => -656 | _ => 0
  | 2 => match j with | 2 => 32924 | 3 => -24737 | 4 => -13065 | 5 => 15612 | 6 => -34467 | 7 => -27402 | 8 => -19923 | 9 => 12930 | 10 => 24006 | 11 => 12269 | _ => 0
  | 3 => match j with | 3 => 37823 | 4 => 10549 | 5 => -25912 | 6 => 40174 | 7 => 32923 | 8 => 24554 | 9 => -18138 | 10 => -20934 | 11 => -14782 | _ => 0
  | 4 => match j with | 4 => 27785 | 5 => -14290 | 6 => 7384 | 7 => 8070 | 8 => -1018 | 9 => -4118 | 10 => -3612 | 11 => -2595 | _ => 0
  | 5 => match j with | 5 => 23830 | 6 => -15719 | 7 => -9832 | 8 => -9596 | 9 => 4410 | 10 => 10049 | 11 => 7510 | _ => 0
  | 6 => match j with | 6 => 15020 | 7 => 13744 | 8 => 6247 | 9 => -8826 | 10 => -6657 | 11 => -6812 | _ => 0
  | 7 => match j with | 7 => 17752 | 8 => -1536 | 9 => -1727 | 10 => -713 | 11 => 4950 | _ => 0
  | 8 => match j with | 8 => 26132 | 9 => -512 | 10 => -2475 | 11 => -8123 | _ => 0
  | 9 => match j with | 9 => 17492 | 10 => -1785 | 11 => 5744 | _ => 0
  | 10 => match j with | 10 => 25995 | 11 => -8522 | _ => 0
  | 11 => match j with | 11 => 16379 | _ => 0
  | _ => 0
private def M6_0_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 34289621 | 1 => 24957 | 2 => -2346 | 3 => 7721 | 4 => 6316 | 5 => -21054 | 7 => -16888 | 8 => -14334 | 9 => -4240 | 10 => -17615 | 11 => 17896 | _ => 0
  | 1 => match j with | 0 => 24957 | 1 => 34313510 | 2 => 5212 | 3 => -6939 | 4 => 2649 | 5 => -29042 | 6 => 7379 | 7 => -11874 | 8 => -11016 | 9 => -5665 | 10 => -23828 | 11 => 34250 | _ => 0
  | 2 => match j with | 0 => -2346 | 1 => 5212 | 2 => 34245640 | 3 => 21262 | 4 => 22902 | 5 => 3656 | 6 => 12202 | 7 => -5436 | 8 => -636 | 9 => 4894 | 10 => -30112 | 11 => 10332 | _ => 0
  | 3 => match j with | 0 => 7721 | 1 => -6939 | 2 => 21262 | 3 => 34277889 | 4 => -29314 | 5 => -15988 | 6 => -7139 | 7 => 20445 | 8 => 27926 | 9 => -32374 | 10 => -3101 | 11 => 5713 | _ => 0
  | 4 => match j with | 0 => 6316 | 1 => 2649 | 2 => 22902 | 3 => -29314 | 4 => 34224948 | 5 => 8664 | 6 => -27840 | 7 => -12981 | 8 => 4038 | 9 => -481 | 10 => 28313 | 11 => 5802 | _ => 0
  | 5 => match j with | 0 => -21054 | 1 => -29042 | 2 => 3656 | 3 => -15988 | 4 => 8664 | 5 => 34332422 | 6 => -22156 | 7 => -5392 | 8 => -22005 | 9 => 28658 | 10 => 26499 | 11 => -19054 | _ => 0
  | 6 => match j with | 1 => 7379 | 2 => 12202 | 3 => -7139 | 4 => -27840 | 5 => -22156 | 6 => 34261609 | 7 => -3266 | 8 => 800 | 9 => -7469 | 10 => -772 | 11 => 6033 | _ => 0
  | 7 => match j with | 0 => -16888 | 1 => -11874 | 2 => -5436 | 3 => 20445 | 4 => -12981 | 5 => -5392 | 6 => -3266 | 7 => 34283451 | 8 => -9410 | 9 => -892 | 10 => -4948 | 11 => -9730 | _ => 0
  | 8 => match j with | 0 => -14334 | 1 => -11016 | 2 => -636 | 3 => 27926 | 4 => 4038 | 5 => -22005 | 6 => 800 | 7 => -9410 | 8 => 34290784 | 9 => 7499 | 10 => 2545 | 11 => -17666 | _ => 0
  | 9 => match j with | 0 => -4240 | 1 => -5665 | 2 => 4894 | 3 => -32374 | 4 => -481 | 5 => 28658 | 6 => -7469 | 7 => -892 | 8 => 7499 | 9 => 34282178 | 10 => 23248 | 11 => -17666 | _ => 0
  | 10 => match j with | 0 => -17615 | 1 => -23828 | 2 => -30112 | 3 => -3101 | 4 => 28313 | 5 => 26499 | 6 => -772 | 7 => -4948 | 8 => 2545 | 9 => 23248 | 10 => 34265900 | 11 => -5732 | _ => 0
  | 11 => match j with | 0 => 17896 | 1 => 34250 | 2 => 10332 | 3 => 5713 | 4 => 5802 | 5 => -19054 | 6 => 6033 | 7 => -9730 | 8 => -17666 | 9 => -17666 | 10 => -5732 | 11 => 34272878 | _ => 0
  | _ => 0
private theorem chk_M6_0 :
    verifyScaledCholeskyDD 12 72 1 M6_0_sc (M6_shift 0) M6_0_Ms M6_0_U M6_0_Del = true := by decide

private def M6_1_sc : Nat → Int | 0 => 1 | 1 => 6 | 2 => 5 | 3 => 6 | 4 => 5 | 5 => 6 | 6 => 2 | 7 => 10 | 8 => 8 | 9 => 10 | 10 => 8 | 11 => 10 | _ => 1
private def M6_1_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 3379452840 | 1 => 573896574 | 2 => 549532188 | 3 => -300290499 | 4 => -557164656 | 5 => -278582328 | 7 => 8894808 | 8 => 188265708 | 9 => -282500883 | 10 => -180633240 | 11 => 278582328 | _ => 0
  | 1 => match j with | 0 => 573896574 | 1 => 107928090 | 2 => 93164148 | 3 => -53769411 | 4 => -97176267 | 5 => -41274198 | 6 => -8894808 | 8 => 30337146 | 9 => -47507013 | 10 => -31564359 | 11 => 47633796 | _ => 0
  | 2 => match j with | 0 => 549532188 | 1 => 93164148 | 2 => 160582536 | 3 => -97176267 | 4 => -124248150 | 5 => -7426422 | 6 => -188265708 | 7 => -30337146 | 9 => -31564359 | 10 => 8400006 | 11 => 59076162 | _ => 0
  | 3 => match j with | 0 => -300290499 | 1 => -53769411 | 2 => -97176267 | 3 => 107928090 | 4 => 93164148 | 5 => -41274198 | 6 => 282500883 | 7 => 47507013 | 8 => 31564359 | 10 => -30337146 | 11 => -47633796 | _ => 0
  | 4 => match j with | 0 => -557164656 | 1 => -97176267 | 2 => -124248150 | 3 => 93164148 | 4 => 160582536 | 5 => -7426422 | 6 => 180633240 | 7 => 31564359 | 8 => -8400006 | 9 => 30337146 | 11 => -59076162 | _ => 0
  | 5 => match j with | 0 => -278582328 | 1 => -41274198 | 2 => -7426422 | 3 => -41274198 | 4 => -7426422 | 5 => 110128200 | 6 => -278582328 | 7 => -47633796 | 8 => -59076162 | 9 => 47633796 | 10 => 59076162 | _ => 0
  | 6 => match j with | 1 => -8894808 | 2 => -188265708 | 3 => 282500883 | 4 => 180633240 | 5 => -278582328 | 6 => 1126484280 | 7 => 191298858 | 8 => 183177396 | 9 => -100096833 | 10 => -185721552 | 11 => -92860776 | _ => 0
  | 7 => match j with | 0 => 8894808 | 2 => -30337146 | 3 => 47507013 | 4 => 31564359 | 5 => -47633796 | 6 => 191298858 | 7 => 35976030 | 8 => 31054716 | 9 => -17923137 | 10 => -32392089 | 11 => -13758066 | _ => 0
  | 8 => match j with | 0 => 188265708 | 1 => 30337146 | 3 => 31564359 | 4 => -8400006 | 5 => -59076162 | 6 => 183177396 | 7 => 31054716 | 8 => 53527512 | 9 => -32392089 | 10 => -41416050 | 11 => -2475474 | _ => 0
  | 9 => match j with | 0 => -282500883 | 1 => -47507013 | 2 => -31564359 | 4 => 30337146 | 5 => 47633796 | 6 => -100096833 | 7 => -17923137 | 8 => -32392089 | 9 => 35976030 | 10 => 31054716 | 11 => -13758066 | _ => 0
  | 10 => match j with | 0 => -180633240 | 1 => -31564359 | 2 => 8400006 | 3 => -30337146 | 5 => 59076162 | 6 => -185721552 | 7 => -32392089 | 8 => -41416050 | 9 => 31054716 | 10 => 53527512 | 11 => -2475474 | _ => 0
  | 11 => match j with | 0 => 278582328 | 1 => 47633796 | 2 => 59076162 | 3 => -47633796 | 4 => -59076162 | 6 => -92860776 | 7 => -13758066 | 8 => -2475474 | 9 => -13758066 | 10 => -2475474 | 11 => 36709400 | _ => 0
  | _ => 0
private def M6_1_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 57918 | 1 => 59453 | 2 => 47440 | 3 => -31108 | 4 => -48099 | 5 => -28860 | 7 => 1536 | 8 => 26004 | 9 => -48776 | 10 => -24950 | 11 => 48099 | _ => 0
  | 1 => match j with | 1 => 18051 | 2 => -1415 | 3 => -4776 | 4 => -3083 | 5 => 12737 | 6 => -5913 | 7 => -5058 | 8 => -4977 | 9 => 2739 | 10 => -1758 | 11 => -89 | _ => 0
  | 2 => match j with | 2 => 41677 | 3 => -34701 | 4 => -19884 | 5 => 27937 | 6 => -45373 | 7 => -38315 | 8 => -29769 | 9 => 17746 | 10 => 36402 | 11 => 16120 | _ => 0
  | 3 => match j with | 3 => 40814 | 4 => 14552 | 5 => -33160 | 6 => 43791 | 7 => 37842 | 8 => 31050 | 9 => -21769 | 10 => -23951 | 11 => -19670 | _ => 0
  | 4 => match j with | 4 => 32549 | 5 => -16395 | 6 => 7640 | 7 => 9953 | 8 => -4433 | 9 => -4644 | 10 => -4091 | 11 => -1038 | _ => 0
  | 5 => match j with | 5 => 28209 | 6 => -14985 | 7 => -9247 | 8 => -8267 | 9 => 4315 | 10 => 9207 | 11 => 9560 | _ => 0
  | 6 => match j with | 6 => 13664 | 7 => 13600 | 8 => 7389 | 9 => -9303 | 10 => -8209 | 11 => -8328 | _ => 0
  | 7 => match j with | 7 => 16586 | 8 => -1757 | 9 => 773 | 10 => -1406 | 11 => 7466 | _ => 0
  | 8 => match j with | 8 => 26530 | 9 => -752 | 10 => -2527 | 11 => -7900 | _ => 0
  | 9 => match j with | 9 => 16412 | 10 => -1894 | 11 => 7374 | _ => 0
  | 10 => match j with | 10 => 26373 | 11 => -8044 | _ => 0
  | 11 => match j with | 11 => 16930 | _ => 0
  | _ => 0
private def M6_1_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 24958116 | 1 => -19410 | 2 => 31020 | 3 => -29850 | 4 => -25398 | 5 => 19512 | 7 => -13968 | 8 => 25992 | 9 => -462 | 10 => -11820 | 11 => 25398 | _ => 0
  | 1 => match j with | 0 => -19410 | 1 => 24913430 | 2 => 16285 | 3 => -23296 | 4 => -6930 | 5 => 26865 | 6 => -2133 | 7 => -17850 | 8 => 7023 | 9 => 17059 | 10 => -3224 | 11 => 4452 | _ => 0
  | 2 => match j with | 0 => 31020 | 1 => 16285 | 2 => 25035246 | 3 => -48953 | 4 => -44167 | 5 => 18246 | 6 => -13454 | 7 => -27955 | 8 => 10398 | 9 => -8867 | 10 => 14516 | 11 => 32365 | _ => 0
  | 3 => match j with | 0 => -29850 | 1 => -23296 | 2 => -48953 | 3 => 24951403 | 4 => 16328 | 5 => 17981 | 6 => -4239 | 7 => -6543 | 8 => -37257 | 9 => 41568 | 10 => -1900 | 11 => 2368 | _ => 0
  | 4 => match j with | 0 => -25398 | 1 => -6930 | 2 => -44167 | 3 => 16328 | 4 => 24973149 | 5 => 22854 | 6 => -15103 | 7 => 11759 | 8 => -54614 | 9 => 26321 | 10 => 20315 | 11 => -14904 | _ => 0
  | 5 => match j with | 0 => 19512 | 1 => 26865 | 2 => 18246 | 3 => 17981 | 4 => 22854 | 5 => 24879156 | 6 => -9329 | 7 => -121 | 8 => 11034 | 9 => -24500 | 10 => 20380 | 11 => -26957 | _ => 0
  | 6 => match j with | 1 => -2133 | 2 => -13454 | 3 => -4239 | 4 => -15103 | 5 => -9329 | 6 => 24988020 | 7 => 26074 | 8 => 13777 | 9 => -8789 | 10 => -43788 | 11 => 20665 | _ => 0
  | 7 => match j with | 0 => -13968 | 1 => -17850 | 2 => -27955 | 3 => -6543 | 4 => 11759 | 5 => -121 | 6 => 26074 | 7 => 24979537 | 8 => -3963 | 9 => 2945 | 10 => -22344 | 11 => 15372 | _ => 0
  | 8 => match j with | 0 => 25992 | 1 => 7023 | 2 => 10398 | 3 => -37257 | 4 => -54614 | 5 => 11034 | 6 => 13777 | 7 => -3963 | 8 => 24966314 | 9 => -22048 | 10 => -41143 | 11 => 53931 | _ => 0
  | 9 => match j with | 0 => -462 | 1 => 17059 | 2 => -8867 | 3 => 41568 | 4 => 26321 | 5 => -24500 | 6 => -8789 | 7 => 2945 | 8 => -22048 | 9 => 24944279 | 10 => 27757 | 11 => -29117 | _ => 0
  | 10 => match j with | 0 => -11820 | 1 => -3224 | 2 => 14516 | 3 => -1900 | 4 => 20315 | 5 => 20380 | 6 => -43788 | 7 => -22344 | 8 => -41143 | 9 => 27757 | 10 => 25033958 | 11 => -26008 | _ => 0
  | 11 => match j with | 0 => 25398 | 1 => 4452 | 2 => 32365 | 3 => 2368 | 4 => -14904 | 5 => -26957 | 6 => 20665 | 7 => 15372 | 8 => 53931 | 9 => -29117 | 10 => -26008 | 11 => 24970482 | _ => 0
  | _ => 0
private theorem chk_M6_1 :
    verifyScaledCholeskyDD 12 12 1 M6_1_sc (M6_shift 1) M6_1_Ms M6_1_U M6_1_Del = true := by decide

private def M6_2_sc : Nat → Int | 0 => 1 | 1 => 5 | 2 => 5 | 3 => 5 | 4 => 5 | 5 => 6 | 6 => 2 | 7 => 9 | 8 => 9 | 9 => 9 | 10 => 9 | 11 => 10 | _ => 1
private def M6_2_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 62582460 | 1 => 11252874 | 2 => 10176522 | 3 => -5888049 | 4 => -10317864 | 5 => -5158932 | 7 => 174408 | 8 => 3486402 | 9 => -5539233 | 10 => -3345060 | 11 => 5158932 | _ => 0
  | 1 => match j with | 0 => 11252874 | 1 => 2109177 | 2 => 1826748 | 3 => -1082232 | 4 => -1905417 | 5 => -809298 | 6 => -174408 | 8 => 594846 | 9 => -985683 | 10 => -618909 | 11 => 933996 | _ => 0
  | 2 => match j with | 0 => 10176522 | 1 => 1826748 | 2 => 2541744 | 3 => -1905417 | 4 => -2239470 | 5 => -47232 | 6 => -3486402 | 7 => -594846 | 9 => -618909 | 10 => 164706 | 11 => 1059972 | _ => 0
  | 3 => match j with | 0 => -5888049 | 1 => -1082232 | 2 => -1905417 | 3 => 2109177 | 4 => 1826748 | 5 => -809298 | 6 => 5539233 | 7 => 985683 | 8 => 618909 | 10 => -594846 | 11 => -933996 | _ => 0
  | 4 => match j with | 0 => -10317864 | 1 => -1905417 | 2 => -2239470 | 3 => 1826748 | 4 => 2541744 | 5 => -47232 | 6 => 3345060 | 7 => 618909 | 8 => -164706 | 9 => 594846 | 11 => -1059972 | _ => 0
  | 5 => match j with | 0 => -5158932 | 1 => -809298 | 2 => -47232 | 3 => -809298 | 4 => -47232 | 5 => 1891476 | 6 => -5158932 | 7 => -933996 | 8 => -1059972 | 9 => 933996 | 10 => 1059972 | _ => 0
  | 6 => match j with | 1 => -174408 | 2 => -3486402 | 3 => 5539233 | 4 => 3345060 | 5 => -5158932 | 6 => 20860820 | 7 => 3750958 | 8 => 3392174 | 9 => -1962683 | 10 => -3439288 | 11 => -1719644 | _ => 0
  | 7 => match j with | 0 => 174408 | 2 => -594846 | 3 => 985683 | 4 => 618909 | 5 => -933996 | 6 => 3750958 | 7 => 703059 | 8 => 608916 | 9 => -360744 | 10 => -635139 | 11 => -269766 | _ => 0
  | 8 => match j with | 0 => 3486402 | 1 => 594846 | 3 => 618909 | 4 => -164706 | 5 => -1059972 | 6 => 3392174 | 7 => 608916 | 8 => 847248 | 9 => -635139 | 10 => -746490 | 11 => -15744 | _ => 0
  | 9 => match j with | 0 => -5539233 | 1 => -985683 | 2 => -618909 | 4 => 594846 | 5 => 933996 | 6 => -1962683 | 7 => -360744 | 8 => -635139 | 9 => 703059 | 10 => 608916 | 11 => -269766 | _ => 0
  | 10 => match j with | 0 => -3345060 | 1 => -618909 | 2 => 164706 | 3 => -594846 | 5 => 1059972 | 6 => -3439288 | 7 => -635139 | 8 => -746490 | 9 => 608916 | 10 => 847248 | 11 => -15744 | _ => 0
  | 11 => match j with | 0 => 5158932 | 1 => 933996 | 2 => 1059972 | 3 => -933996 | 4 => -1059972 | 6 => -1719644 | 7 => -269766 | 8 => -15744 | 9 => -269766 | 10 => -15744 | 11 => 630492 | _ => 0
  | _ => 0
private def M6_2_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 7908 | 1 => 7115 | 2 => 6435 | 3 => -3723 | 4 => -6524 | 5 => -3914 | 7 => 199 | 8 => 3968 | 9 => -6304 | 10 => -3807 | 11 => 6524 | _ => 0
  | 1 => match j with | 1 => 1432 | 2 => -81 | 3 => -395 | 4 => -849 | 5 => 2496 | 6 => -1218 | 7 => -987 | 8 => -1024 | 9 => 351 | 10 => -532 | 11 => 195 | _ => 0
  | 2 => match j with | 2 => 4699 | 3 => -5046 | 4 => -2995 | 5 => 5102 | 6 => -7441 | 7 => -5986 | 8 => -5451 | 9 => 2712 | 10 => 6782 | 11 => 2348 | _ => 0
  | 3 => match j with | 3 => 3633 | 4 => 1632 | 5 => -3337 | 6 => 4780 | 7 => 3992 | 8 => 4050 | 9 => -2656 | 10 => -1908 | 11 => -2886 | _ => 0
  | 4 => match j with | 4 => 2928 | 5 => -1403 | 6 => 795 | 7 => 1320 | 8 => -1821 | 9 => -549 | 10 => -636 | 11 => 504 | _ => 0
  | 5 => match j with | 5 => 2712 | 6 => -1415 | 7 => -548 | 8 => -140 | 9 => 521 | 10 => 666 | 11 => 1529 | _ => 0
  | 6 => match j with | 6 => 1028 | 7 => 848 | 8 => 1109 | 9 => -829 | 10 => -1485 | 11 => -1092 | _ => 0
  | 7 => match j with | 7 => 1165 | 8 => 99 | 9 => 794 | 10 => -466 | 11 => 1110 | _ => 0
  | 8 => match j with | 8 => 1042 | 9 => -591 | 10 => -555 | 11 => -367 | _ => 0
  | 9 => match j with | 9 => 615 | 10 => 263 | 11 => 368 | _ => 0
  | 10 => match j with | 10 => 719 | 11 => -12 | _ => 0
  | 11 => match j with | 11 => 1124 | _ => 0
  | _ => 0
private def M6_2_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 45996 | 1 => -1050 | 2 => -5370 | 3 => 1239 | 4 => 2472 | 5 => -1680 | 7 => -4020 | 8 => -1326 | 9 => -1065 | 10 => 216 | 11 => -2472 | _ => 0
  | 1 => match j with | 0 => -1050 | 1 => 55576 | 2 => -333 | 3 => -1015 | 4 => -1397 | 5 => -5102 | 6 => 96 | 7 => -2501 | 8 => 2118 | 9 => -5407 | 10 => -2276 | 11 => 2300 | _ => 0
  | 2 => match j with | 0 => -5370 | 1 => -333 | 2 => 47213 | 3 => 1239 | 4 => -74 | 5 => -2492 | 6 => 2581 | 7 => -368 | 8 => -2775 | 9 => 78 | 10 => -1895 | 11 => -797 | _ => 0
  | 3 => match j with | 0 => 1239 | 1 => -1015 | 2 => 1239 | 3 => 51866 | 4 => 2667 | 5 => 3171 | 6 => -1806 | 7 => -1545 | 8 => -107 | 9 => 2853 | 10 => 2065 | 11 => -1077 | _ => 0
  | 4 => match j with | 0 => 2472 | 1 => -1397 | 2 => -74 | 3 => 2667 | 4 => 53590 | 5 => 1666 | 6 => 2003 | 7 => 3244 | 8 => 2629 | 9 => 3277 | 10 => -382 | 11 => -3969 | _ => 0
  | 5 => match j with | 0 => -1680 | 1 => -5102 | 2 => -2492 | 3 => 3171 | 4 => 1666 | 5 => 54398 | 6 => 651 | 7 => 6666 | 8 => -1163 | 9 => 2937 | 10 => -1498 | 11 => -1398 | _ => 0
  | 6 => match j with | 1 => 96 | 2 => 2581 | 3 => -1806 | 4 => 2003 | 5 => 651 | 6 => 51841 | 7 => -5072 | 8 => 1552 | 9 => 778 | 10 => 4532 | 11 => -3391 | _ => 0
  | 7 => match j with | 0 => -4020 | 1 => -2501 | 2 => -368 | 3 => -1545 | 4 => 3244 | 5 => 6666 | 6 => -5072 | 7 => 46716 | 8 => -4177 | 9 => 5623 | 10 => 6696 | 11 => -3233 | _ => 0
  | 8 => match j with | 0 => -1326 | 1 => 2118 | 2 => -2775 | 3 => -107 | 4 => 2629 | 5 => -1163 | 6 => 1552 | 7 => -4177 | 8 => 56500 | 9 => -2863 | 10 => -1807 | 11 => -1868 | _ => 0
  | 9 => match j with | 0 => -1065 | 1 => -5407 | 2 => 78 | 3 => 2853 | 4 => 3277 | 5 => 2937 | 6 => 778 | 7 => 5623 | 8 => -2863 | 9 => 56857 | 10 => 2207 | 11 => -2819 | _ => 0
  | 10 => match j with | 0 => 216 | 1 => -2276 | 2 => -1895 | 3 => 2065 | 4 => -382 | 5 => -1498 | 6 => 4532 | 7 => 6696 | 8 => -1807 | 9 => 2207 | 10 => 50239 | 11 => -947 | _ => 0
  | 11 => match j with | 0 => -2472 | 1 => 2300 | 2 => -797 | 3 => -1077 | 4 => -3969 | 5 => -1398 | 6 => -3391 | 7 => -3233 | 8 => -1868 | 9 => -2819 | 10 => -947 | 11 => 56445 | _ => 0
  | _ => 0
private theorem chk_M6_2 :
    verifyScaledCholeskyDD 12 36 1 M6_2_sc (M6_shift 2) M6_2_Ms M6_2_U M6_2_Del = true := by decide

private def M2_sc : Nat → Int | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 | _ => 1
private def M2_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 2229198 | 1 => -607425 | 3 => -64743 | _ => 0
  | 1 => match j with | 0 => -607425 | 1 => 2229198 | 2 => 64743 | _ => 0
  | 2 => match j with | 1 => 64743 | 2 => 743066 | 3 => -202475 | _ => 0
  | 3 => match j with | 0 => -64743 | 2 => -202475 | 3 => 743066 | _ => 0
  | _ => 0
private def M2_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 1258 | 1 => -483 | 3 => -103 | _ => 0
  | 1 => match j with | 1 => 1162 | 2 => 111 | 3 => -43 | _ => 0
  | 2 => match j with | 2 => 1521 | 3 => -529 | _ => 0
  | 3 => match j with | 3 => 1426 | _ => 0
  | _ => 0
private def M2_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 646634 | 1 => 189 | 3 => 88 | _ => 0
  | 1 => match j with | 0 => 189 | 1 => 645665 | 2 => 504 | 3 => 217 | _ => 0
  | 2 => match j with | 1 => 504 | 2 => 646502 | 3 => -518 | _ => 0
  | 3 => match j with | 0 => 88 | 1 => 217 | 2 => -518 | 3 => 646489 | _ => 0
  | _ => 0
private theorem chk_M2 :
    verifyScaledCholeskyDD 4 12 1 M2_sc (M2_int muCap3OrbitSF) M2_Ms M2_U M2_Del = true := by decide

/-! ## Section 5. Headline All-Dimension Erratum E35 Closure Theorem (`∀ n ≥ 4`) -/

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
