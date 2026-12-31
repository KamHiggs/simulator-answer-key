import Std

/- Lower bound lemma for the multi-target scope check.
   A nonempty zero-test equation on up to two signed units says
   x i = ± x j. Use an index outside the active set for constant zero.
   Eliminate at most one variable per equation. No linear algebra axioms. -/
namespace Sparse
abbrev Eqn := Nat × Nat × Bool
abbrev Vec := Nat → Int
def twist (s : Bool) (z : Int) := if s then -z else z
def ok (x : Vec) (e : Eqn) := x e.1 = twist e.2.2 (x e.2.1)
def bounded (x : Vec) := ∀ i, -1 ≤ x i ∧ x i ≤ 1
def witness (live : List Nat) (es : List Eqn) :=
  ∃ x : Vec, bounded x ∧ (∀ i, i ∉ live → x i = 0) ∧
    (∃ i ∈ live, x i ≠ 0) ∧ ∀ e ∈ es, ok x e

private def put (x : Vec) (a b : Nat) (s : Bool) : Vec :=
  fun i => if i = a then twist s (x b) else x i

private def substRow (a b : Nat) (s : Bool) (e : Eqn) : Eqn :=
  (if e.1 = a then b else e.1, if e.2.1 = a then b else e.2.1,
   xor (xor e.2.2 (decide (e.1 = a) && s)) (decide (e.2.1 = a) && s))

private theorem restore (x : Vec) (a b : Nat) (s : Bool) (e : Eqn)
    (h : ok x (substRow a b s e)) : ok (put x a b s) e := by
  obtain ⟨i,j,t⟩ := e
  by_cases hi : i = a <;> by_cases hj : j = a <;>
    cases s <;> cases t <;> simp [ok,substRow,put,twist,hi,hj] at h ⊢ <;> omega

private theorem eliminate {L : List Nat} {es : List Eqn} (nd : L.Nodup)
    {a b : Nat} {s : Bool} (ha : a ∈ L) (ne : a ≠ b)
    (hw : witness (L.erase a) (es.map (substRow a b s))) :
    ∃ x : Vec, bounded x ∧ (∀ i, i ∉ L → x i = 0) ∧
       (∃ i ∈ L, x i ≠ 0) ∧ ok x (a,b,s) ∧ ∀ e ∈ es, ok x e := by
  obtain ⟨y,hy,out,⟨j,hj,nz⟩,eq⟩ := hw
  refine ⟨put y a b s,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases h : i = a
    · have := hy b
      cases s <;> simp [put,h,twist] <;> omega
    · simpa [put,h] using hy i
  · intro i hi
    have no : i ≠ a := fun h => hi (h.symm ▸ ha)
    simpa [put,no] using out i (fun m => hi (List.mem_of_mem_erase m))
  · have no : j ≠ a := by
      intro h
      subst j
      exact nd.not_mem_erase hj
    exact ⟨j,List.mem_of_mem_erase hj,by simpa [put,no] using nz⟩
  · simp [ok,put,Ne.symm ne]
  · exact fun e he => restore y a b s e (eq _ (List.mem_map_of_mem he))

theorem shorter (es : List Eqn) (L : List Nat) (nd : L.Nodup)
    (lt : es.length < L.length) : witness L es := by
  cases es with
  | nil =>
    cases L with
    | nil => simp at lt
    | cons a t =>
      refine ⟨fun j => if j = a then 1 else 0,?_,?_,⟨a,by simp,by simp⟩,by simp⟩
      · intro i
        by_cases h : i = a <;> simp [h]
      · intro i h
        simp at h
        simp [h.1]
  | cons e es =>
    obtain ⟨a,b,s⟩ := e
    simp only [List.length_cons] at lt
    by_cases same : a = b
    · subst b
      have len : es.length < (L.erase a).length := by
        by_cases h : a ∈ L
        · rw [List.length_erase_of_mem h]; omega
        · rw [List.erase_of_not_mem h]; omega
      obtain ⟨x,hx,out,⟨j,hj,nz⟩,eq⟩ := shorter es _ (nd.erase a) len
      have z := out a nd.not_mem_erase
      refine ⟨x,hx,fun i hi => out i (fun h => hi (List.mem_of_mem_erase h)),
        ⟨j,List.mem_of_mem_erase hj,nz⟩,?_⟩
      exact List.forall_mem_cons.mpr ⟨by simp [ok,z,twist],eq⟩
    by_cases ha : a ∈ L
    · have len : (es.map (substRow a b s)).length < (L.erase a).length := by
        rw [List.length_erase_of_mem ha,List.length_map]; omega
      obtain ⟨x,hx,out,nz,hd,eq⟩ := eliminate nd ha same (shorter (es.map (substRow a b s)) _ (nd.erase a) len)
      exact ⟨x,hx,out,nz,List.forall_mem_cons.mpr ⟨hd,eq⟩⟩
    by_cases hb : b ∈ L
    · obtain ⟨x,hx,out,⟨j,hj,nz⟩,eq⟩ := shorter es (L.erase b) (nd.erase b) (by rw [List.length_erase_of_mem hb]; omega)
      have z := out b nd.not_mem_erase
      have z' := out a (fun h => ha (List.mem_of_mem_erase h))
      exact ⟨x,hx,fun i hi => out i (fun h => hi (List.mem_of_mem_erase h)),
        ⟨j,List.mem_of_mem_erase hj,nz⟩,List.forall_mem_cons.mpr ⟨by simp [ok,z,z',twist],eq⟩⟩
    obtain ⟨x,hx,out,nz,eq⟩ := shorter es L nd (by omega)
    exact ⟨x,hx,out,nz,List.forall_mem_cons.mpr ⟨by simp [ok,out a ha,out b hb,twist],eq⟩⟩

termination_by es.length
decreasing_by all_goals simp_all only [List.length_map, List.length_cons, Nat.lt_succ_self]

/- Each scalar answer is the signed difference of the two endpoints.
   A free outside label can be included only if it has a coordinate in live. -/
inductive Tree (α : Type) where
  | leaf (result : α)
  | ask (e : Eqn) (next : Int → Tree α)
variable {α : Type}
def path : Tree α → List Eqn
  | .leaf _ => []
  | .ask e f => e :: path (f 0)
def execute (x : Vec) : Tree α → α
  | .leaf r => r
  | .ask e f => execute x (f (x e.1 - twist e.2.2 (x e.2.1)))
private theorem matchZero (x : Vec) (t : Tree α) (h : ∀ e ∈ path t, ok x e) :
    execute x t = execute (fun _ => 0) t := by
  induction t with
  | leaf _ => rfl
  | ask e f ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    unfold ok at a
    rw [execute,execute,a,Int.sub_self]
    have z : twist e.2.2 0 = 0 := by simp [twist]
    rw [z,Int.sub_self]
    exact ih 0 b

theorem adaptive (L : List Nat) (nd : L.Nodup) (t : Tree α)
    (lt : (path t).length < L.length) :
    ∃ x : Vec, bounded x ∧ (∀ i, i ∉ L → x i = 0) ∧
      (∃ i ∈ L, x i ≠ 0) ∧ execute x t = execute (fun _ => 0) t := by
  obtain ⟨x,hb,hz,hn,hw⟩ := shorter _ L nd lt
  exact ⟨x,hb,hz,hn,matchZero x t hw⟩

#print axioms shorter
#print axioms adaptive
end Sparse
