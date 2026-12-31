import Replay
import Sparse

/- Coded archive application of the sparse zero-branch lemma. Inputs are ordinal target codes.
   Values at 0,4,12 are the payment parameters. Outside codes use their own coordinates.
   No raw parsing or simulator is part of this proof. -/
namespace Several
open Sparse Replay
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def moves (rs : List Entry) : List (List Nat) :=
  rs.flatMap fun r => r.2.2.map fun i => r.2.2.erase i
def bill (x : Vec) (v : List Nat) :=
  Basket.amount (fun i => if i < 15 then ZeroPath.prices (x 0,x 4,x 12) i else x i) v
def possible : List (List Nat) :=
  [[],
   [0, 8, 21],
   [0, 8, 22],
   [0, 9],
   [0, 9, 21],
   [0, 9, 22],
   [1, 9, 20],
   [1, 10, 20],
   [2],
   [3],
   [4, 7],
   [4, 7, 12, 16],
   [4, 7, 13, 16],
   [4, 12],
   [4, 13],
   [4, 14, 7, 12],
   [4, 14, 7, 13],
   [4, 14, 7, 16],
   [4, 14, 12, 16],
   [4, 14, 13, 16],
   [5],
   [6],
   [7, 12],
   [7, 13],
   [8],
   [11, 0],
   [11, 0, 8],
   [11, 0, 9],
   [11, 0, 21],
   [11, 0, 22],
   [11, 1, 9],
   [11, 1, 10],
   [11, 1, 20],
   [11, 8, 21],
   [11, 8, 22],
   [11, 9],
   [11, 9, 20],
   [11, 9, 21],
   [11, 9, 22],
   [11, 10, 20],
   [14, 7, 12, 16],
   [14, 7, 13, 16],
   [15],
   [24]]
theorem originalZero (x : Vec) (v : Entry) (h : v ∈ archive) : bill x v.2.2.dropLast = 0 := by
  have hm : (archive.all fun t => ([[], [2], [3], [4, 7], [4, 14, 7, 12], [4, 14, 7, 13], [5], [6], [8], [11, 0], [11, 0, 8], [11, 0, 9], [11, 1, 9], [11, 1, 10]] : List (List Nat)).contains t.2.2.dropLast) = true := by decide +kernel
  have mem := List.contains_iff_mem.mp (List.all_eq_true.mp hm v h)
  generalize v.2.2.dropLast = l at mem ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [bill,Basket.amount,ZeroPath.prices] <;> omega

theorem reduces (v : List Nat) (h : v ∈ moves archive) :
    ∃ e, ∀ x : Vec, x 25 = 0 → ok x e → bill x v = 0 := by
  have hm : (moves archive).all possible.contains = true := by decide +kernel
  have mem := List.contains_iff_mem.mp (List.all_eq_true.mp hm v h)
  simp only [possible,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨(25,25,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,hz] <;> omega
  · refine ⟨(0,21,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(0,22,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(0,25,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(0,21,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(0,22,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(0,20,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(0,20,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(25,25,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(25,25,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(25,25,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(12,16,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(12,16,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(4,12,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(4,12,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(25,25,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(25,25,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(12,16,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(4,16,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(4,16,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(25,25,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(25,25,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(4,12,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(4,12,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(25,25,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(25,25,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(25,25,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(25,25,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(21,25,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(22,25,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(25,25,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(25,25,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(20,25,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(0,21,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(0,22,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(0,25,true), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices,hz] <;> omega
  · refine ⟨(0,20,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(0,21,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(0,22,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(0,20,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(4,16,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(4,16,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,ZeroPath.prices] <;> omega
  · refine ⟨(15,25,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,hz] <;> omega
  · refine ⟨(24,25,false), ?_⟩
    intro x hz
    simp [ok,twist,bill,Basket.amount,hz] <;> omega


def usable : List Nat := [15,16,20,21,22,24]
def live (free : List Nat) := 0 :: 4 :: 12 :: free
def validSet (free : List Nat) := free.Nodup ∧ ∀ i ∈ free, i ∈ usable

theorem lower (free : List Nat) (hf : validSet free) (qs : List (List Nat))
    (legal : ∀ v ∈ qs, v ∈ moves archive) (short : qs.length < 3 + free.length) :
    ∃ x : Vec, bounded x ∧ (∀ i, i ∉ live free → x i = 0) ∧
      (∃ j ∈ live free, x j ≠ 0) ∧ ∀ v ∈ qs, bill x v = 0 := by
  have off (i : Nat) (hi : i ∉ usable) : i ∉ free := fun h => hi (hf.2 i h)
  have nd : (live free).Nodup := by
    simp [live,hf.1,off 0 (by decide),off 4 (by decide),off 12 (by decide)]
  classical
  have all (v : List Nat) : ∃ e, v ∈ moves archive → ∀ x : Vec, x 25 = 0 → ok x e → bill x v = 0 := by
    by_cases hv : v ∈ moves archive
    · obtain ⟨e,he⟩ := reduces v hv
      exact ⟨e,fun _ => he⟩
    · exact ⟨(25,25,false), fun h => (hv h).elim⟩
  let equation := fun v => Classical.choose (all v)
  have len : (qs.map equation).length < (live free).length := by simp [live]; omega
  obtain ⟨x,b,o,n,h⟩ := Sparse.shorter _ _ nd len
  have z := o 25 (by simp [live,off 25 (by decide)])
  exact ⟨x,b,o,n,fun v hv => Classical.choose_spec (all v) (legal v hv) x z (h _ (List.mem_map_of_mem hv))⟩

def extra : Nat → List Nat
  | 15 => [15]
  | 16 => [14,7,13,16]
  | 20 => [11,1,20]
  | 21 => [11,0,21]
  | 22 => [11,0,22]
  | 24 => [24]
  | _ => []

def listFor (free : List Nat) := [[0,9],[7,12],[4,12]] ++ free.map extra

theorem available (free : List Nat) (hf : validSet free) :
    (listFor free).length = 3 + free.length ∧
    ∀ v ∈ listFor free, v ∈ moves recorded := by
  refine ⟨by simp [listFor]; omega, ?_⟩
  intro v h
  obtain h | h := List.mem_append.mp h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hu := hf.2 i hi
    simp only [usable,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem recover (free : List Nat) (hf : validSet free) (x y : Vec)
    (h : ∀ v ∈ listFor free, bill x v = bill y v) :
    ∀ i ∈ live free, x i = y i := by
  have a := h [0,9] (by simp [listFor])
  have m := h [7,12] (by simp [listFor])
  have p := h [4,12] (by simp [listFor])
  simp [bill,Basket.amount,ZeroPath.prices] at a m p
  intro i hi
  simp only [live, List.mem_cons] at hi
  rcases hi with rfl | rfl | rfl | hi
  · omega
  · omega
  · omega
  · have r := h (extra i) (List.mem_append.mpr (Or.inr (List.mem_map_of_mem hi)))
    have hu := hf.2 i hi
    simp only [usable,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [extra,bill,Basket.amount,ZeroPath.prices] at r <;> omega

inductive Plan (α : Type) where
  | leaf (result : α)
  | ask (v : List Nat) (next : Int → Plan α)
variable {α : Type}
def branch : Plan α → List (List Nat)
  | .leaf _ => []
  | .ask v f => v :: branch (f 0)
def run (x : Vec) : Plan α → α
  | .leaf r => r
  | .ask v f => run x (f (bill x v))
private theorem atZero (x : Vec) (t : Plan α) (h : ∀ v ∈ branch t, bill x v = 0) :
    run x t = run (fun _ => 0) t := by
  have z (v : List Nat) : bill (fun _ => 0) v = 0 := by
    induction v with
    | nil => rfl
    | cons i t ih =>
      unfold bill at *
      rw [Basket.amount,ih]
      simp only [Int.add_zero]
      split
      · unfold ZeroPath.prices
        split <;> rfl
      · rfl
  induction t with
  | leaf _ => rfl
  | ask v f ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    rw [run,run,a,z]
    exact ih 0 b

theorem adaptiveLower (free : List Nat) (hf : validSet free) (t : Plan α)
    (legal : ∀ v ∈ branch t, v ∈ moves archive) (short : (branch t).length < 3 + free.length) :
    ∃ x : Vec, bounded x ∧ (∀ i, i ∉ live free → x i = 0) ∧
      (∃ j ∈ live free, x j ≠ 0) ∧ run x t = run (fun _ => 0) t := by
  obtain ⟨x,b,o,n,h⟩ := lower free hf _ legal short
  exact ⟨x,b,o,n,atZero x t h⟩

#print axioms adaptiveLower
#print axioms originalZero
#print axioms reduces
#print axioms lower
#print axioms available
#print axioms recover
end Several
