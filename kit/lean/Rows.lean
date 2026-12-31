import Contexts
/- Row selection for all clipping thresholds at once.
   Split the columns at their first visible difference, then recurse on
   the two smaller lists. The selected rows do not depend on the cap. -/
namespace Rows
open Contexts
variable {D : Type}
theorem least (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ex : ∃ m, m < n ∧ P m
    · obtain ⟨m,hm,hp⟩ := ex
      exact ih m hm hp
    · exact ⟨n,hn,fun m hm => Nat.le_of_not_lt (fun lt => ex ⟨m,lt,hm⟩)⟩

theorem partition (s : List D) (f : D → Bool) :
    (s.filter f).length + (s.filter (fun x => !(f x))).length = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases h : f a <;> simp [h] <;> omega

variable (w : D → D → Nat)
def covers (s rows : List D) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ t : Nat,
  (∀ p ∈ rows, min t (w p a) = min t (w p b)) → ∀ p, min t (w p a) = min t (w p b)

theorem choose (s : List D) (hs : 0 < s.length) :
    ∃ rows, rows.length + 1 ≤ s.length ∧ covers w s rows := by
  classical
  generalize en : s.length = n at *
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    let P := fun (t : Nat) => ∃ a ∈ s, ∃ b ∈ s, ∃ p, min t (w p a) ≠ min t (w p b)
    by_cases ex : ∃ t, P t
    · obtain ⟨t,⟨a,ha,b,hb,p,hne⟩,low⟩ := least P ex
      let f := fun z => decide (min t (w p z) = min t (w p a))
      let l := s.filter f
      let r := s.filter (fun z => !(f z))
      have tot : l.length + r.length = n := (partition s f).trans en
      have pl : 0 < l.length := List.length_pos_of_mem
        (show a ∈ l from List.mem_filter.mpr ⟨ha,by simp [f]⟩)
      have pr : 0 < r.length := List.length_pos_of_mem
        (show b ∈ r from List.mem_filter.mpr ⟨hb,by simp [f,Ne.symm hne]⟩)
      obtain ⟨x,hx,cx⟩ := ih l.length (by omega) l rfl pl
      obtain ⟨y,hy,cy⟩ := ih r.length (by omega) r rfl pr
      refine ⟨p :: (x ++ y),by simp only [List.length_cons,List.length_append]; omega,?_⟩
      intro u hu v hv m eq q
      by_cases h : min m (w q u) = min m (w q v)
      · exact h
      · have le := low m ⟨u,hu,v,hv,q,h⟩
        have ep := eq p (by simp)
        have et : min t (w p u) = min t (w p v) := by omega
        have ef : f u = f v := by simp [f,et]
        cases hh : f u with
        | true =>
          exact cx u (List.mem_filter.mpr ⟨hu,hh⟩) v
            (List.mem_filter.mpr ⟨hv,ef.symm.trans hh⟩) m
            (fun i hi => eq i (by simp [hi])) q
        | false =>
          exact cy u (List.mem_filter.mpr ⟨hu,by simp [hh]⟩) v
            (List.mem_filter.mpr ⟨hv,by simp [← ef,hh]⟩) m
            (fun i hi => eq i (by simp [hi])) q
    · refine ⟨[],by simp; omega,?_⟩
      intro u hu v hv m _ q
      apply Classical.byContradiction
      intro h
      exact ex ⟨m,u,hu,v,hv,q,h⟩
end Rows

namespace Rows
open Contexts
variable {D : Type} (w : D → D → Nat) (e : D)

theorem outside (s : List D) (size : 3 ≤ s.length) (other : ∃ b, b ≠ e) :
    ∃ rows, rows.length + 1 ≤ s.length ∧ covers w s rows ∧ ∃ p ∈ rows, p ≠ e := by
  obtain ⟨rows,len,cov⟩ := choose w s (by omega)
  by_cases h : ∃ p ∈ rows, p ≠ e
  · exact ⟨rows,len,cov,h⟩
  · obtain ⟨b,ne⟩ := other
    refine ⟨[e,b],size,?_,b,by simp,ne⟩
    intro u hu v hv t eq
    apply cov u hu v hv t
    intro p hp
    have he : p = e := Classical.byContradiction (fun no => h ⟨p,hp,no⟩)
    exact eq p (by simp [he])

variable (k : Nat)
theorem increment (a p : D) (l : List D) :
    probe w e k (a::l) (some p) =
      ((probe w e k (a::l) none).1,
       min k ((probe w e k (a::l) none).2 + w p a)) := by
  have hs : run w k l (some a, min k (0+w p a)) =
       ((run w k l (some a,0)).1,min k (w p a+(run w k l (some a,0)).2)) :=
    shift w k l (some a) _ 0 (w p a) (by omega)
  simp [run] at hs
  simp [probe,out,run,step,add,hs,Nat.add_comm]

theorem detect_empty (p : D) (ne : p ≠ e) (a : D) (l : List D)
    (z : probe w e k [] none = probe w e k (a::l) none)
    (b : probe w e k [] (some p) = probe w e k (a::l) (some p)) : False := by
  rw [increment,← z] at b
  exact ne (congrArg Prod.fst b)

/- s lists the d labels. The same list of at most d tests works at every cap. -/
theorem fixed_upper (s : List D) (all : ∀ z, z ∈ s)
    (size : 3 ≤ s.length) (other : ∃ b, b ≠ e) :
    ∃ tests : List (Option D), tests.length ≤ s.length ∧
      ∀ cap : Nat, ∀ u v : List D,
        (∀ p ∈ tests, probe w e cap u p = probe w e cap v p) →
        ∀ x y, out w e cap (x++u++y) = out w e cap (x++v++y) := by
  obtain ⟨rows,len,cov,p,hp,ne⟩ := outside w e s size other
  refine ⟨none :: rows.map some, by simpa, ?_⟩
  intro cap u v h
  have z := h none (by simp)
  have r (q : D) (hq : q ∈ rows) := h (some q) (by simp [hq])
  apply (contexts w e cap p e ne u v).mp
  match u,v with
  | [],[] => exact fun _ => rfl
  | [],b::t => exact False.elim (detect_empty w e cap p ne b t z (r p hp))
  | a::l,[] => exact False.elim (detect_empty w e cap p ne a l z.symm (r p hp).symm)
  | a::l,b::t =>
    rintro (_|q)
    · exact z
    · rw [increment,increment,← z]
      have hrow := cov a (all a) b (all b) (cap - (probe w e cap (a::l) none).2)
      have same := hrow (by
        intro i hi
        have hm := r i hi
        rw [increment,increment,← z] at hm
        have hh := (Prod.mk.inj hm).2
        omega) q
      congr 1
      omega

#print axioms choose
#print axioms fixed_upper
end Rows
