import Scope

namespace Basket
open ZeroPath

def allowed : List (List Nat) :=
  [[], [0, 8], [0, 8, 11], [0, 9], [0, 9, 11], [0, 11], [1, 9], [1, 9, 11], [1, 10], [1, 10, 11], [1, 11], [2], [3], [4, 7], [4, 7, 12], [4, 7, 12, 14], [4, 7, 13], [4, 7, 13, 14], [4, 7, 14], [4, 12], [4, 12, 14], [4, 13], [4, 13, 14], [5], [6], [7, 12], [7, 12, 14], [7, 13], [7, 13, 14], [8], [8, 11], [9, 11], [10, 11]]

def amount (x : Nat → Int) : List Nat → Int
  | [] => 0
  | i :: tail => x i + amount x tail

theorem reduction (r : List Nat) (hr : r ∈ allowed) :
    ∃ f : Form, ∀ x : Nat → Int, TwoRules.edited x →
      amount x r = ask (x 0, x 4, x 12) f := by
  simp only [allowed, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Form.none, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.a, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.none, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.a, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.none, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.none, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.a, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.none, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.a, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.none, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.none, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.none, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.none, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.none, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.c, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.none, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.c, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.none, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.nc, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.add, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.b, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.add, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.b, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.none, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.none, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.sub, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.nb, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.sub, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.nb, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.none, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.na, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.na, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega
  · refine ⟨Form.na, ?_⟩
    intro x hx
    unfold TwoRules.edited at hx
    simp only [amount, ask]
    all_goals omega

/- Only the second test on the zero branch must be legal. -/
theorem cannot_certify (r : List Nat) (next : Int → List Nat)
    (hr : r ∈ allowed) (hs : next 0 ∈ allowed) :
    ∃ x : Nat → Int, TwoRules.edited x ∧
      (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧ (x 0 ≠ 0 ∨ x 4 ≠ 0 ∨ x 12 ≠ 0) ∧
      amount x r = 0 ∧ amount x (next (amount x r)) = 0 := by
  obtain ⟨f,hf⟩ := reduction r hr
  obtain ⟨g,hg⟩ := reduction (next 0) hs
  obtain ⟨u,hu,hf0,hg0⟩ := two_miss f (fun _ => g)
  obtain ⟨hx,hb,hn⟩ := valid u hu
  have hz : amount (prices u) r = 0 := (hf _ hx).trans hf0
  refine ⟨prices u,hx,hb,hn,hz,?_⟩
  rw [hz]
  exact (hg _ hx).trans hg0

/- The outside target is a separate integer. The fourth response includes
   indices 11 and 0 as well as this target. -/
theorem extended (x y : Nat → Int) (z t : Int)
    (hx : TwoRules.edited x) (hy : TwoRules.edited y)
    (a : amount x [0,8] + z = amount y [0,8] + t)
    (m : amount x [7,12] = amount y [7,12])
    (p : amount x [4,12] = amount y [4,12])
    (s : amount x [11,0] + z = amount y [11,0] + t) :
    z = t ∧ ∀ j, j < 15 → x j = y j := by
  simp only [amount] at a m p s
  have dx := hx
  have dy := hy
  unfold TwoRules.edited at dx dy
  have eq : z = t := by omega
  refine ⟨eq, ?_⟩
  intro j hj
  exact ExtraTarget.clean x y hx hy (by omega) (by omega) (by omega) j hj

#print axioms reduction
#print axioms cannot_certify
#print axioms extended
end Basket
