module

public import E35AllNClosure

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`PalomarSolution.lean` — Zero-`sorry` discharge matching `PalomarChallenge.lean` bit-for-bit.
-/

set_option autoImplicit false

@[expose] public section

namespace PalomarChallenge

open E35AllNClosure

theorem target_e35_all_n_ge_4 (n : Nat) (hn : 4 ≤ n) :
    ShearFourierFeasible n D_cap3 muCap3OrbitSF ∧
    6 * muCap3OrbitSF 1 = (D_cap3 : Int) :=
  link1_muCap3_shearFourier_feasible_all_n_ge_4 n hn

end PalomarChallenge
