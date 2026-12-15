module

public import E35AllNClosure

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`PalomarSolution.lean` — Verified zero-`sorry` proof discharging the zero-import
target signature in `PalomarChallenge.lean` via `E35AllNClosure`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

@[expose] public section

namespace PalomarChallenge

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

def quadFn (d : Nat) (M : Nat → Nat → Int) (v : Nat → Int) : Int :=
  sumRange d (fun i => sumRange d (fun j => M i j * v i * v j))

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


private def toLibPoly5 (p : Poly5) : E35AllNClosure.Poly5 :=
  ⟨p.c0, p.c1, p.c2, p.c3, p.c4, p.c5⟩

private theorem sumRange_eq : ∀ n f, sumRange n f = E35AllNClosure.sumRange n f := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ k ih => intro f; simp only [sumRange, E35AllNClosure.sumRange, ih]

private theorem sumRange_congr_local {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem pow3_eq : ∀ n, pow3 n = E35AllNClosure.pow3 n := by
  intro n; induction n with
  | zero => rfl
  | succ k ih => simp only [pow3, E35AllNClosure.pow3, ih]

private theorem quadFn_eq (d : Nat) (M N : Nat → Nat → Int) (v : Nat → Int)
    (h : ∀ i j, i < d → j < d → M i j = N i j) :
    quadFn d M v = E35AllNClosure.quadFn d N v := by
  unfold quadFn E35AllNClosure.quadFn
  rw [← sumRange_eq]
  apply sumRange_congr_local; intro i hi
  rw [← sumRange_eq]
  apply sumRange_congr_local; intro j hj
  rw [h i j hi hj]

private theorem s3_poly_match_bool :
    (List.range 17).all (fun t => (List.range 3).all (fun i => (List.range 3).all (fun j =>
      toLibPoly5 (S3_poly t i j) == E35AllNClosure.S3_poly t i j))) = true := by
  decide

private theorem q6r_poly_match_bool :
    (List.range 17).all (fun t => (List.range 6).all (fun i => (List.range 6).all (fun j =>
      toLibPoly5 (Q6r_poly t i j) == E35AllNClosure.Q6r_poly t i j))) = true := by
  decide

private theorem q6i_poly_match_bool :
    (List.range 17).all (fun t => (List.range 6).all (fun i => (List.range 6).all (fun j =>
      toLibPoly5 (Q6i_poly t i j) == E35AllNClosure.Q6i_poly t i j))) = true := by
  decide

private theorem m2_basis_match_bool :
    (List.range 17).all (fun t => (List.range 4).all (fun i => (List.range 4).all (fun j =>
      M2_basis t i j == E35AllNClosure.M2_basis t i j))) = true := by
  decide

private theorem mu_match_bool :
    (List.range 17).all (fun t => muCap3OrbitSF t == E35AllNClosure.muCap3OrbitSF t) = true := by
  decide

private theorem toLibPoly5_scale (s : Int) (p : Poly5) :
    toLibPoly5 (Poly5.scale s p) = E35AllNClosure.Poly5.scale s (toLibPoly5 p) := rfl

private theorem s3_basis_match (q : Int) (t i j : Nat) (ht : t < 17) (hi : i < 3) (hj : j < 3) :
    S3_basis q t i j = E35AllNClosure.S3_basis q t i j := by
  have h := s3_poly_match_bool
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have hp := h t ht i hi j hj
  change (toLibPoly5 (S3_poly t i j)).eval q = (E35AllNClosure.S3_poly t i j).eval q
  rw [hp]

private theorem m6_basis_match (q : Int) (t i j : Nat) (ht : t < 17) (hi : i < 12) (hj : j < 12) :
    M6_basis q t i j = E35AllNClosure.M6_basis q t i j := by
  have hr := q6r_poly_match_bool
  have him := q6i_poly_match_bool
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hr him
  change (toLibPoly5 (M6_poly t i j)).eval q = (E35AllNClosure.M6_poly t i j).eval q
  unfold M6_poly E35AllNClosure.M6_poly
  by_cases hi6 : i < 6 <;> by_cases hj6 : j < 6
  · simp only [hi6, hj6, ↓reduceIte, toLibPoly5_scale, hr t ht i hi6 j hj6]
  · simp only [hi6, hj6, ↓reduceIte, toLibPoly5_scale, him t ht i hi6 (j - 6) (by omega)]
  · simp only [hi6, hj6, ↓reduceIte, toLibPoly5_scale, him t ht (i - 6) (by omega) j hj6]
  · simp only [hi6, hj6, ↓reduceIte, hr t ht (i - 6) (by omega) (j - 6) (by omega)]

private theorem m2_basis_match (t i j : Nat) (ht : t < 17) (hi : i < 4) (hj : j < 4) :
    M2_basis t i j = E35AllNClosure.M2_basis t i j := by
  have h := m2_basis_match_bool
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h t ht i hi j hj

private theorem mu_match (t : Nat) (ht : t < 17) :
    muCap3OrbitSF t = E35AllNClosure.muCap3OrbitSF t := by
  have h := mu_match_bool
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h t ht

theorem target_e35_all_n_ge_4 (n : Nat) (hn : 4 ≤ n) :
    ShearFourierFeasible n D_cap3 muCap3OrbitSF ∧
    6 * muCap3OrbitSF 1 = (D_cap3 : Int) := by
  have hlib := E35AllNClosure.link1_muCap3_shearFourier_feasible_all_n_ge_4 n hn
  refine ⟨⟨hlib.1.hn, hlib.1.hD, hlib.1.norm_0, fun t ht => by rw [mu_match t ht]; exact hlib.1.nonneg t ht, ?_, ?_, ?_⟩, hlib.2⟩
  · intro v
    have hq := hlib.1.psd_S3 v
    rw [quadFn_eq 3 _ (E35AllNClosure.S3_int (E35AllNClosure.pow3 (n - 2) : Int) E35AllNClosure.muCap3OrbitSF) v]
    · exact hq
    · intro i j hi hj
      unfold S3_int E35AllNClosure.S3_int
      rw [← sumRange_eq, pow3_eq]
      apply sumRange_congr_local; intro t ht
      rw [mu_match t ht, s3_basis_match _ t i j ht hi hj]
  · intro v
    have hq := hlib.1.psd_M6 v
    rw [quadFn_eq 12 _ (E35AllNClosure.M6_int (E35AllNClosure.pow3 (n - 2) : Int) E35AllNClosure.muCap3OrbitSF) v]
    · exact hq
    · intro i j hi hj
      unfold M6_int E35AllNClosure.M6_int
      rw [← sumRange_eq, pow3_eq]
      apply sumRange_congr_local; intro t ht
      rw [mu_match t ht, m6_basis_match _ t i j ht hi hj]
  · intro v
    have hq := hlib.1.psd_M2 v
    rw [quadFn_eq 4 _ (E35AllNClosure.M2_int E35AllNClosure.muCap3OrbitSF) v]
    · exact hq
    · intro i j hi hj
      unfold M2_int E35AllNClosure.M2_int
      rw [← sumRange_eq]
      apply sumRange_congr_local; intro t ht
      rw [mu_match t ht, m2_basis_match t i j ht hi hj]

end PalomarChallenge
