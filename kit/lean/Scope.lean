import Rows
import TwoRules
import Adaptive

namespace Scope
open Contexts

/- Here d is the cardinality of the alphabet, directly in the type. -/
theorem uniform_fin (d : Nat) (hd : 3 ≤ d)
    (w : Fin d → Fin d → Nat) (e : Fin d) :
    ∃ tests : List (Option (Fin d)), tests.length ≤ d ∧
      ∀ cap : Nat, ∀ u v : List (Fin d),
        (∀ p ∈ tests, probe w e cap u p = probe w e cap v p) →
        ∀ x y, out w e cap (x++u++y) = out w e cap (x++v++y) := by
  have h : ∀ z, z ∈ List.ofFn (fun i : Fin d => i) := by
    intro z
    exact List.mem_ofFn.mpr ⟨z,rfl⟩
  have h' : ∃ b, b ≠ e := by
    let z : Fin d := ⟨0,by omega⟩
    let u : Fin d := ⟨1,by omega⟩
    by_cases hz : z = e
    · exact ⟨u,by rw [← hz]; simp [u,z]⟩
    · exact ⟨z,hz⟩
  simpa only [List.length_ofFn] using
    Rows.fixed_upper w e _ h (by simpa only [List.length_ofFn]) h'

/- A nonzero all-target assignment that balances every encoded basket. -/
def hidden (i : Nat) : Int :=
  if i = 2 then 1 else if i = 5 ∨ i = 6 then -1 else 0
theorem blind : TwoRules.allTargets hidden ∧ hidden 2 ≠ 0 ∧ ¬TwoRules.edited hidden := by
  simp [TwoRules.allTargets,TwoRules.edited,hidden]

#print axioms uniform_fin
#print axioms blind
end Scope

/- Post-review strengthening. The strategy can choose its two questions
   without knowing the cap. The responses still use the actual cap. -/
namespace Uniform
open Contexts Adaptive
variable (w : Bool → Bool → Nat) (k : Nat)

def pickRow (o : Bool × Nat) : Bool :=
  if o = (false,0) then true else
  if w false false = w false true then true else
  if w true false = w true true then false else
  decide (min (w true false) (w true true) < min (w false false) (w false true))

def nextTest (o : Bool × Nat) : Option Bool :=
  if zeroB w then some false else some (pickRow w o)

def record (u : W) :=
  let a := test w k u (first w)
  (a,test w k u (nextTest w a))

theorem row (o : Bool × Nat) (h : o ≠ (false,0)) (a b p : Bool)
    (eq : clip k o.2 (w (pickRow w o) a) = clip k o.2 (w (pickRow w o) b)) :
    clip k o.2 (w p a) = clip k o.2 (w p b) := by
  simp only [pickRow,if_neg h] at eq
  unfold clip at *
  split at eq
  · cases p <;> cases a <;> cases b <;> omega
  · split at eq
    · cases p <;> cases a <;> cases b <;> omega
    · by_cases lt : min (w true false) (w true true) < min (w false false) (w false true)
      · simp only [decide_eq_true lt] at eq
        cases p <;> cases a <;> cases b <;> omega
      · simp only [decide_eq_false lt] at eq
        cases p <;> cases a <;> cases b <;> omega

theorem same_on_empty (u : W) (h : record w k [] = record w k u) : u = [] := by
  cases u with
  | nil => rfl
  | cons a l =>
    exfalso
    apply not_empty w k a l
    have e := (Prod.mk.inj h).1
    have f := (Prod.mk.inj h).2
    simp only [answers,← e]
    refine Prod.ext rfl ?_
    rw [← e] at f
    have j : second w k (test w k [] (first w)) = nextTest w (test w k [] (first w)) := by
      by_cases z : zeroB w
      · simp [second,nextTest,z]
      · simp [second,nextTest,first,z,test,probe,out,run,pick,pickRow]
    rw [j]
    exact f

theorem sufficient_all (u v : W) (h : record w k u = record w k v) :
    ∀ x y, out w false k (x++u++y) = out w false k (x++v++y) := by
  cases u with
  | nil => rw [same_on_empty w k v h]; exact fun _ _ => rfl
  | cons a l =>
    cases v with
    | nil => exact False.elim (List.cons_ne_nil _ _ (same_on_empty w k _ h.symm))
    | cons b r =>
      apply (contexts w false k false true (by decide) _ _).mp
      by_cases z : zeroB w
      · simp only [record,first,nextTest,if_pos z] at h
        obtain ⟨hb,ha⟩ := Prod.mk.inj h
        rintro (_|p)
        · rw [collapse w k z,collapse w k z] at hb
          exact hb
        · cases p
          · exact ha
          · exact hb
      · simp only [record,first,nextTest,if_neg z] at h
        obtain ⟨ho,hp⟩ := Prod.mk.inj h
        rw [← ho] at hp
        rintro (_|p)
        · exact ho
        · change bare w k (a::l) = bare w k (b::r) at ho
          change test w k (a::l) (some (pickRow w (bare w k (a::l)))) =
                 test w k (b::r) (some (pickRow w (bare w k (a::l)))) at hp
          change test w k (a::l) (some p) = test w k (b::r) (some p)
          by_cases sp : bare w k (a::l) = (false,0)
          · by_cases hk : 0 < k
            · apply select w k hk z a b l r ho _ p
              simpa only [pick,pickRow,sp,if_true] using hp
            · rw [prefix_test,prefix_test,← ho]
              simp [clip,show k = 0 by omega]
          · rw [prefix_test,prefix_test,← ho] at hp ⊢
            exact Prod.ext rfl (row w k _ sp a b p (Prod.mk.inj hp).2)

#print axioms sufficient_all
end Uniform

namespace ZeroPath
/- The nine possible responses on the conditional solution space. -/
inductive Form where
  | none | a | na | b | nb | c | nc | sub | add
open Form
abbrev Triple := Int × Int × Int
def ask (u : Triple) : Form → Int
  | .none => 0
  | .a => u.1
  | .na => -u.1
  | .b => u.2.1
  | .nb => -u.2.1
  | .c => u.2.2
  | .nc => -u.2.2
  | .sub => u.2.2 - u.2.1
  | .add => u.2.2 + u.2.1

def prices (u : Triple) (i : Nat) : Int :=
  match i with
  | 0 | 1 => u.1
  | 11 => -u.1
  | 4 => u.2.1
  | 7 => -u.2.1
  | 12 | 13 => u.2.2
  | 14 => -u.2.2
  | _ => 0

def alternatives : List Triple := [(1,0,0),(0,1,0),(0,0,1),(0,1,1),(0,1,-1)]

theorem valid (u : Triple) (h : u ∈ alternatives) :
    TwoRules.edited (prices u) ∧
    (∀ i, -1 ≤ prices u i ∧ prices u i ≤ 1) ∧
    (prices u 0 ≠ 0 ∨ prices u 4 ≠ 0 ∨ prices u 12 ≠ 0) := by
  have bound : ∀ i, -1 ≤ prices u i ∧ prices u i ≤ 1 := by
    intro i
    simp [alternatives] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> unfold prices <;> split <;> decide
  refine ⟨?_,bound,?_⟩
  · simp [TwoRules.edited,prices]
    omega
  · simp [alternatives] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide

/- Take the second question on the branch where the first answer was 0.
   Even a strategy chosen adaptively cannot rule out every one-cent error. -/
theorem two_miss (first : Form) (second : Int → Form) :
    ∃ u ∈ alternatives, ask u first = 0 ∧ ask u (second (ask u first)) = 0 := by
  have pair (i j : Form) :
      alternatives.any (fun u => ask u i == 0 && ask u j == 0) = true := by
    cases i <;> cases j <;> decide
  obtain ⟨u,hu,h⟩ := List.any_eq_true.mp (pair first (second 0))
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨u, hu, h.1, by rw [h.1]; exact h.2⟩

#print axioms valid
#print axioms two_miss
end ZeroPath

namespace ExtraTarget
open TwoRules
/- Basket 88 ends with a member of the original 15 after moving 11 last.
   Its charged positions are 0 and 9 instead of the original 0 and 8. -/
theorem clean (x y : Nat → Int) (hx : edited x) (hy : edited y)
    (a : x 0 + x 9 = y 0 + y 9) (m : x 7 + x 12 = y 7 + y 12)
    (p : x 4 + x 12 = y 4 + y 12) (j : Nat) (hj : j < 15) : x j = y j := by
  apply reorders x y hx hy _ m p j hj
  unfold edited at hx hy
  omega

/- The first, fourth, and fifth amounts below are a+z, z, a respectively.
   The four-query theorem needs only the first four. -/
theorem recover (a b c z A B C Z : Int)
    (one : a+z = A+Z) (two : c-b = C-B) (three : c+b = C+B) (four : z=Z) :
    a=A ∧ b=B ∧ c=C ∧ z=Z := by omega
#print axioms clean
#print axioms recover
end ExtraTarget
