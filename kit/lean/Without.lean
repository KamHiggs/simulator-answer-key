import Full

/- Review addendum. Remove pair 88 from the menu of replay questions.
   All original payments are still evidence. The rows and the definitions
   of feasible, bill, direct, moves and branch come from the unchanged ZIP. -/
namespace Without
open Full Several Replay Sparse
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def kept : List Entry := recorded.filter (fun r => r.1 != 88)
def ask (free : List Nat) : List (List Nat) :=
  [[0,8,22],[7,12],[4,12]] ++ free.map extra

theorem available (free : List Nat) (hf : validSet free) :
    (ask free).length = 3 + free.length ∧
    ∀ v ∈ ask free, v ∈ moves kept := by
  refine ⟨by simp [ask]; omega, ?_⟩
  intro v h
  obtain h | h := List.mem_append.mp h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hu := hf.2 i hi
    simp only [usable,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem recover (free : List Nat) (hf : validSet free) (x y : Vec)
    (hx : feasible free x) (hy : feasible free y)
    (h : ∀ v ∈ ask free, Basket.amount x v = Basket.amount y v) : x = y := by
  have matchBill (v : List Nat) (hv : v ∈ ask free) : bill x v = bill y v := by
    change Basket.amount (expand x) v = Basket.amount (expand y) v
    rw [normalize x hx.2.2, normalize y hy.2.2]
    exact h v hv
  have z : x 22 = y 22 := by
    by_cases present : 22 ∈ free
    · have e := matchBill (extra 22) (List.mem_append.mpr (Or.inr (List.mem_map_of_mem present)))
      simp [extra,bill,Basket.amount,ZeroPath.prices] at e
      omega
    · rw [hx.2.1 22 (by decide) present,hy.2.1 22 (by decide) present]
  have a := matchBill [0,8,22] (by simp [ask])
  simp [bill,Basket.amount,ZeroPath.prices] at a
  apply recoverFull free hf x y hx hy
  intro v hv
  simp only [listFor,List.cons_append,List.nil_append,List.mem_cons] at hv
  rcases hv with rfl | hv
  · have factor : bill x [0,9] = bill y [0,9] := by
      simp [bill,Basket.amount,ZeroPath.prices]
      omega
    change Basket.amount (expand x) [0,9] = Basket.amount (expand y) [0,9] at factor
    rwa [normalize x hx.2.2, normalize y hy.2.2] at factor
  · exact h v (by simp only [ask,List.cons_append,List.nil_append,List.mem_cons]; exact Or.inr hv)

-- Even an adaptive tester using the smaller menu must pay the old lower bound.
theorem lower {α : Type} (free : List Nat) (hf : validSet free) (t : Plan α)
    (legal : ∀ v ∈ branch t, v ∈ moves kept) (short : (branch t).length < 3 + free.length) :
    ∃ p : Vec, feasible free p ∧ (∃ j ∈ live free, p j ≠ 0) ∧
      (∀ r ∈ archive, Basket.amount p r.2.2.dropLast = 0) ∧
      direct p t = direct (fun _ => 0) t := by
  apply lowerFull free hf t _ short
  intro v hv
  obtain ⟨r,hr,w⟩ := List.mem_flatMap.mp (legal v hv)
  exact List.mem_flatMap.mpr ⟨r,(List.mem_filter.mp (List.mem_filter.mp hr).1).1,w⟩

#print axioms available
#print axioms recover
#print axioms lower
end Without

namespace Witness12
open Several Replay Full Sparse
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def oneCent : Vec := fun i => if i = 24 then 1 else 0
def zero : Vec := fun _ => 0
def remaining := moves (archive.filter (fun r => r.1 != 12 || r.2.1 != 0))

-- Only one permitted final choice sees the perturbation, even including references.
theorem unique :
    (archive.flatMap fun r => r.2.2.filterMap fun i =>
      if Basket.amount oneCent (r.2.2.erase i) != 0 then
        some (r.1,r.2.1,i) else none) = [(12,0,3)] := by decide +kernel

-- The two admissible vectors keep the original payments fixed.
theorem admissible (free : List Nat) (h : 24 ∈ free) :
    feasible free oneCent ∧ feasible free zero ∧ oneCent 24 ≠ zero 24 ∧
    ∀ r ∈ archive, Basket.amount oneCent r.2.2.dropLast = 0 := by
  refine ⟨⟨?_,?_,?_⟩, ⟨?_,?_,?_⟩, by decide, ?_⟩
  · intro i
    unfold oneCent
    split <;> decide
  · intro i _ hi
    have hne : i ≠ 24 := by intro eq; exact hi (eq.symm ▸ h)
    simp [oneCent,hne]
  · apply (conditional _).mpr
    simp [TwoRules.edited,oneCent]
  · intro i
    simp [zero]
  · intros
    rfl
  · apply (conditional _).mpr
    simp [TwoRules.edited,zero]
  · have s : (archive.all fun r => Basket.amount oneCent r.2.2.dropLast == 0) = true := by decide +kernel
    intro r hr
    exact eq_of_beq (List.all_eq_true.mp s r hr)

theorem indistinguishable {α : Type} (t : Plan α) (legal : ∀ v ∈ branch t, v ∈ remaining) :
    direct oneCent t = direct zero t := by
  have s : (remaining.all fun v => Basket.amount oneCent v == 0 && Basket.amount zero v == 0) = true := by decide +kernel
  induction t with
  | leaf _ => rfl
  | ask v f ih =>
    have h := List.all_eq_true.mp s v (legal v (by simp [branch]))
    have he : Basket.amount oneCent v = 0 ∧ Basket.amount zero v = 0 := by simpa using h
    simp only [direct,he.1,he.2]
    exact ih 0 (fun x hx => legal x (List.mem_cons_of_mem _ hx))

#print axioms unique
#print axioms admissible
#print axioms indistinguishable
end Witness12
