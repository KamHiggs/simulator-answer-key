import Std

/- Author follow-up. Coordinates refer to the exact two support lists used
   by compare_rows.py. Agreement on indices beyond 14 is never required. -/
namespace TwoRules

def allTargets (x : Nat → Int) : Prop :=
  x 0 + x 8 + x 11 = 0 ∧ x 0 + x 9 + x 11 = 0 ∧
  x 1 + x 9 + x 11 = 0 ∧ x 1 + x 10 + x 11 = 0 ∧
  x 2 + x 5 = 0 ∧ x 2 + x 6 = 0 ∧ x 3 = 0 ∧
  x 4 + x 7 + x 12 = 0 ∧ x 4 + x 7 + x 12 + x 14 = 0 ∧
  x 4 + x 7 + x 13 = 0 ∧ x 4 + x 7 + x 13 + x 14 = 0 ∧ x 8 = 0

def edited (x : Nat → Int) : Prop :=
  x 0 + x 8 + x 11 = 0 ∧ x 0 + x 9 + x 11 = 0 ∧
  x 0 + x 11 = 0 ∧ x 1 + x 9 + x 11 = 0 ∧
  x 1 + x 10 + x 11 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧
  x 4 + x 7 = 0 ∧ x 4 + x 7 + x 12 + x 14 = 0 ∧
  x 4 + x 7 + x 13 + x 14 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 8 = 0

def form (x : Nat → Int) : Prop :=
  x 1 = x 0 ∧ x 3 = 0 ∧ x 5 = -x 2 ∧ x 6 = -x 2 ∧
  x 8 = 0 ∧ x 9 = 0 ∧ x 10 = 0 ∧ x 11 = -x 0 ∧
  x 12 = -(x 4 + x 7) ∧ x 13 = -(x 4 + x 7) ∧ x 14 = 0

theorem exact (x : Nat → Int) : allTargets x ↔ form x := by
  unfold allTargets form
  constructor <;> intro h <;> repeat' first | constructor | omega

theorem intersection (x : Nat → Int) (h : allTargets x) :
    edited x ↔ x 2 = 0 ∧ x 4 + x 7 = 0 := by
  rw [exact] at h
  unfold form at h
  unfold edited
  constructor <;> intro t <;> repeat' first | constructor | omega

theorem four (x y : Nat → Int) (hx : allTargets x) (hy : allTargets y)
    (a : x 0 = y 0) (t : x 2 = y 2) (p : x 4 = y 4) (q : x 7 = y 7)
    (j : Nat) (hj : j < 15) : x j = y j := by
  rw [exact] at hx hy
  unfold form at hx hy
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => omega
  | _ + 15 => omega

/- The three scalar responses in OrderTest distinguish all integer solutions,
   irrespective of the chosen radius. Query feasibility is a separate check. -/
theorem reorders (x y : Nat → Int) (hx : edited x) (hy : edited y)
    (a : x 0 + x 8 = y 0 + y 8) (m : x 7 + x 12 = y 7 + y 12)
    (p : x 4 + x 12 = y 4 + y 12) (j : Nat) (hj : j < 15) : x j = y j := by
  unfold edited at hx hy
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => omega
  | _ + 15 => omega

#print axioms exact
#print axioms intersection
#print axioms four
#print axioms reorders
end TwoRules

namespace TwoRules
theorem leaves (r : Nat) (hr : 1 ≤ r) : (4*r + 1)^2 < (2*r + 1)^3 := by
  cases r with
  | zero => omega
  | succ n =>
    have id : (2*(n+1)+1)^3 =
        (4*(n+1)+1)^2 + 8*n^3 + 20*n^2 + 14*n + 2 := by grind
    rw [id]
    omega
#print axioms leaves
end TwoRules
