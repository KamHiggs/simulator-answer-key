import Contexts
/- Two labels. The designated ending for empty is false. For an arbitrary
   table and positive cap we exhibit two tests, choosing the second after
   receiving the first, and show that all contexts are then determined. -/
namespace Adaptive
open Contexts
abbrev W := List Bool
variable (w : Bool → Bool → Nat) (k : Nat)
abbrev test := probe w false k
def bare (u : W) := test w k u none
def clip (n p : Nat) := min k (n+p)

theorem prefix_test (a p : Bool) (l : W) :
    test w k (a::l) (some p) =
      ((bare w k (a::l)).1,clip k (bare w k (a::l)).2 (w p a)) := by
  have hs : run w k l (some a, min k (0+w p a)) =
       ((run w k l (some a,0)).1,min k (w p a+(run w k l (some a,0)).2)) :=
    shift w k l (some a) _ 0 (w p a) (by omega)
  simp [run] at hs
  simp [test,bare,probe,out,run,step,add,hs,clip,Nat.add_comm]

theorem zero_path (hk : 0 < k) (l : W)
    (h : bare w k (true::l) = (false,0)) : w true false = 0 := by
  have tail (s : W) (p : Bool) (n : Nat) (hn : n = 0 → p = true)
      (hb : (run w k s (some p,n)).1.getD false = false)
      (hc : (run w k s (some p,n)).2 = 0) : w true false = 0 := by
    induction s generalizing p n with
    | nil =>
      change n = 0 at hc
      change p = false at hb
      exact False.elim (by have := hn hc; simp_all)
    | cons a s ih =>
      by_cases good : w true false = 0
      · exact good
      · apply ih a (min k (n+w p a)) _ hb hc
        intro hh
        rw [hn (by omega)] at hh
        cases a
        · omega
        · rfl
  have h : ((run w k l (some true,0)).1.getD false,(run w k l (some true,0)).2) = (false,0) := by
    simpa [run,bare,test,probe,out,step,add] using h
  exact tail l true 0 (fun _ => rfl) (congrArg Prod.fst h) (congrArg Prod.snd h)

def pick (o : Bool × Nat) : Bool :=
  if o = (false,0) then true
  else if clip k o.2 (w false false) = clip k o.2 (w false true) then true else false

theorem select (hk : 0 < k) (hn : ¬ (w true false = 0 ∧ w true true = 0))
    (a b : Bool) (l r : W) (same : bare w k (a::l) = bare w k (b::r))
    (ht : test w k (a::l) (some (pick w k (bare w k (a::l)))) =
          test w k (b::r) (some (pick w k (bare w k (a::l))))) (p : Bool) :
    test w k (a::l) (some p) = test w k (b::r) (some p) := by
  rw [prefix_test,prefix_test,← same] at ht ⊢
  have hv := (Prod.mk.inj ht).2
  by_cases ha : a = b
  · rw [ha]
  by_cases special : bare w k (a::l) = (false,0)
  · have hb := same.symm.trans special
    have z : w true false = 0 := by
      cases a <;> cases b
      · contradiction
      · exact zero_path w k hk r hb
      · exact zero_path w k hk l special
      · contradiction
    have ht' : w true true ≠ 0 := fun hz => hn ⟨z,hz⟩
    exfalso
    simp only [pick,special,if_true,clip] at hv
    cases a <;> cases b <;> first | contradiction | omega
  · simp only [pick,if_neg special] at hv
    split at hv
    · rename_i he
      cases p
      · cases a <;> cases b <;> simp [he]
      · rw [hv]
    · rename_i he
      exfalso
      cases a <;> cases b <;> first | contradiction | exact he hv | exact he hv.symm
end Adaptive

namespace Adaptive
open Contexts
variable (w : Bool → Bool → Nat) (k : Nat)
def zeroB : Prop := w true false = 0 ∧ w true true = 0
instance : Decidable (zeroB w) := by unfold zeroB; infer_instance

def first : Option Bool := if zeroB w then some true else none
def second (o : Bool × Nat) : Option Bool :=
  if zeroB w then some false else some (pick w k o)

def answers (u : W) :=
  let a := test w k u (first w)
  (a,test w k u (second w k a))

theorem collapse (z : zeroB w) (a : Bool) (l : W) :
    test w k (a::l) (some true) = bare w k (a::l) := by
  have hh : w true a = 0 := by cases a; exact z.1; exact z.2
  have bd := bounded w k (a::l) none 0 (by omega)
  change (bare w k (a::l)).2 ≤ k at bd
  rw [prefix_test,hh]
  simp [clip,bd]

theorem not_empty (a : Bool) (l : W) : answers w k [] ≠ answers w k (a::l) := by
  have emp (p : Bool) : test w k [] (some p) = (p,0) := by
    simp [test,probe,out,run,step,add]
  by_cases z : zeroB w
  · simp only [answers,first,second,if_pos z,emp,prefix_test]
    intro h
    have h1 := (Prod.mk.inj (Prod.mk.inj h).1).1
    have h2 := (Prod.mk.inj (Prod.mk.inj h).2).1
    exact Bool.noConfusion (h1.trans h2.symm)
  · simp only [answers,first,second,if_neg z]
    intro h
    have h1 : (false,0) = bare w k (a::l) := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    change test w k [] (some (pick w k (false,0))) =
      test w k (a::l) (some (pick w k (bare w k (a::l)))) at h2
    rw [prefix_test,← h1] at h2
    simp [pick,emp] at h2

theorem sufficient (hk : 0 < k) (u v : W) (h : answers w k u = answers w k v) :
    ∀ x y, out w false k (x++u++y) = out w false k (x++v++y) := by
  apply (contexts w false k false true (by decide) u v).mp
  cases u with
  | nil =>
    cases v with
    | nil => exact fun _ => rfl
    | cons b r => exact False.elim (not_empty w k b r h)
  | cons a l =>
    cases v with
    | nil => exact False.elim (not_empty w k a l h.symm)
    | cons b r =>
      by_cases z : zeroB w
      · simp only [answers,first,second,if_pos z] at h
        obtain ⟨hb,ha⟩ := Prod.mk.inj h
        rintro (_|p)
        · rw [collapse w k z,collapse w k z] at hb
          exact hb
        · cases p
          · exact ha
          · exact hb
      · simp only [answers,first,second,if_neg z] at h
        obtain ⟨ho,hp⟩ := Prod.mk.inj h
        rw [← ho] at hp
        rintro (_|p)
        · exact ho
        · exact select w k hk z a b l r ho hp p
#print axioms sufficient
end Adaptive
