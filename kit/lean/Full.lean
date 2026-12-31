import Several
/- Additional link between parametric prices and an arbitrary vector of item offsets.
   Start at the ordered target codes and the conditional equations. -/
namespace Full
open Several Replay Sparse
set_option maxHeartbeats 3000000

def expand (x : Vec) : Vec :=
  fun i => if i < 15 then ZeroPath.prices (x 0,x 4,x 12) i else x i

def feasible (free : List Nat) (x : Vec) : Prop :=
  bounded x ∧ (∀ i, 15 ≤ i → i ∉ free → x i = 0) ∧ cancels x (recorded.map rule1)

theorem normalize (x : Vec) (h : cancels x (recorded.map rule1)) : expand x = x := by
  have hx := (conditional x).mp h
  unfold TwoRules.edited at hx
  funext i
  by_cases hi : i < 15
  · simp only [expand, if_pos hi]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
      simp only [ZeroPath.prices] <;> omega
    | _ + 15 => omega
  · simp [expand,hi]

theorem recoverFull (free : List Nat) (hf : validSet free) (x y : Vec)
    (hx : feasible free x) (hy : feasible free y)
    (h : ∀ v ∈ listFor free, Basket.amount x v = Basket.amount y v) : x = y := by
  have r := recover free hf x y (by
    intro v hv
    change Basket.amount (expand x) v = Basket.amount (expand y) v
    rw [normalize x hx.2.2, normalize y hy.2.2]
    exact h v hv)
  have a := r 0 (by simp [live])
  have b := r 4 (by simp [live])
  have c := r 12 (by simp [live])
  funext i
  by_cases hi : i < 15
  · have e : expand x i = expand y i := by simp [expand, hi, a,b,c]
    rwa [normalize x hx.2.2, normalize y hy.2.2] at e
  · by_cases f : i ∈ free
    · exact r i (by simp [live,f])
    · rw [hx.2.1 i (by omega) f,hy.2.1 i (by omega) f]

variable {α : Type}
def direct (x : Vec) : Plan α → α
  | .leaf r => r
  | .ask v f => direct x (f (Basket.amount x v))

theorem sameRun (x : Vec) (t : Plan α) : direct (expand x) t = Several.run x t := by
  induction t with
  | leaf _ => rfl
  | ask v f ih => exact ih (bill x v)

theorem lowerFull (free : List Nat) (hf : validSet free) (t : Plan α)
    (legal : ∀ v ∈ branch t, v ∈ moves archive) (short : (branch t).length < 3 + free.length) :
    ∃ p : Vec, feasible free p ∧ (∃ j ∈ live free, p j ≠ 0) ∧
      (∀ r ∈ archive, Basket.amount p r.2.2.dropLast = 0) ∧
      direct p t = direct (fun _ => 0) t := by
  obtain ⟨x,bd,out,⟨j,hj,nz⟩,eq⟩ := adaptiveLower free hf t legal short
  have ex (i : Nat) (h : i ∈ live free) : expand x i = x i := by
    simp only [live,List.mem_cons] at h
    rcases h with rfl|rfl|rfl|h
    · rfl
    · rfl
    · rfl
    · have u := hf.2 i h
      simp only [usable,List.mem_cons,List.not_mem_nil,or_false] at u
      have k : ¬ i < 15 := by omega
      simp [expand,k]
  refine ⟨expand x, ⟨?_,?_,?_⟩,⟨j,hj,by rwa [ex j hj]⟩, originalZero x, ?_⟩
  · intro i
    have a := bd 0
    have b := bd 4
    have c := bd 12
    by_cases h : i < 15
    · simp only [expand,if_pos h]
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
        simp only [ZeroPath.prices] <;> omega
      | _ + 15 => omega
    · simpa only [expand,if_neg h] using bd i
  · intro i hi n
    have k : i ∉ live free := by simp [live,n]; omega
    simp [expand, Nat.not_lt.mpr hi, out i k]
  · apply (conditional _).mpr
    simp [TwoRules.edited,expand,ZeroPath.prices] <;> omega
  · have z := normalize (fun _ => 0) (by apply (conditional _).mpr; simp [TwoRules.edited])
    rw [sameRun,eq,← sameRun,z]
#print axioms normalize
#print axioms recoverFull
#print axioms sameRun
#print axioms lowerFull
end Full
