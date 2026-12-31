import Std
/- Weighted adjacency. The output hides whether the ending is the default
   because a word is empty. Two different incoming letters recover this
   distinction from the one-letter prefix tests. No rectangularity needed. -/
namespace Contexts
variable {D : Type} (weight : D → D → Nat) (e : D) (k : Nat)
abbrev St (D : Type) := Option D × Nat
def add : Option D → D → Nat
  | none, _ => 0
  | some a, b => weight a b
def step (p : St D) (t : D) : St D :=
  (some t, min k (p.2 + add weight p.1 t))
def run (w : List D) (p : St D) := w.foldl (step weight k) p
def out (w : List D) : D × Nat :=
  let v := run weight k w (none,0)
  (v.1.getD e,v.2)
def profile (w : List D) (a : Option D) := run weight k w (a,0)

theorem append_run (x y : List D) (p : St D) :
    run weight k (x++y) p = run weight k y (run weight k x p) := by
  simp [run,List.foldl_append]

theorem shift (w : List D) (a : Option D) (i j m : Nat) (h : i = min k (m+j)) :
    run weight k w (a,i) =
     let p := run weight k w (a,j)
     (p.1,min k (m+p.2)) := by
  induction w generalizing a i j with
  | nil => simp [run,h]
  | cons t xs ih =>
    exact ih (some t) (min k (i+add weight a t)) (min k (j+add weight a t)) (by omega)

theorem bounded (w : List D) (a : Option D) (i : Nat) (h : i ≤ k) :
    (run weight k w (a,i)).2 ≤ k := by
  induction w generalizing a i with
  | nil => exact h
  | cons t xs ih => exact ih (some t) (min k (i+add weight a t)) (by omega)

theorem from_profile (w : List D) (p : St D) (hp : p.2 ≤ k) :
    run weight k w p =
      ((profile weight k w p.1).1,min k (p.2+(profile weight k w p.1).2)) :=
  shift weight k w p.1 p.2 0 p.2 (by omega)

def combine (x y : Option D → St D) (a : Option D) : St D :=
  let p := x a
  ((y p.1).1,min k (p.2+(y p.1).2))

theorem join (x y : List D) :
    profile weight k (x++y) = combine k (profile weight k x) (profile weight k y) := by
  funext a
  unfold profile
  rw [append_run,from_profile weight k y _ (bounded weight k x a 0 (by omega))]
  rfl

-- Reading an incoming label a is the same as prefixing that single letter.
def probe (w : List D) (a : Option D) :=
  out weight e k (a.toList ++ w)
theorem observe (w : List D) (a : Option D) :
    probe weight e k w a =
      ((profile weight k w a).1.getD e,(profile weight k w a).2) := by
  cases a with
  | none => rfl
  | some t => simp [probe,profile,out,run,step,add]

theorem last_some (t : D) (w : List D) :
    ∃ b, ∀ a, (profile weight k (t::w) a).1 = some b := by
  have tail : ∀ (b : D) (xs : List D), ∃ c, ∀ i, (run weight k xs (some b,i)).1 = some c := by
    intro b xs
    induction xs generalizing b with
    | nil => exact ⟨b, fun _ => rfl⟩
    | cons x xs ih =>
      obtain ⟨c,hc⟩ := ih x
      exact ⟨c,fun i => hc (min k (i+add weight (some b) x))⟩
  obtain ⟨b,hb⟩ := tail t w
  exact ⟨b,fun a => hb (min k (0+add weight a t))⟩

theorem distinct (s t : D) (hne : s ≠ t) (b : D) (w : List D)
    (h : ∀ a, probe weight e k [] a = probe weight e k (b::w) a) : False := by
  obtain ⟨c,hc⟩ := last_some weight k b w
  have he (x : D) : x = c := by
    have hm := h (some x)
    rw [observe,observe,hc] at hm
    exact (Prod.mk.inj hm).1
  exact hne ((he s).trans (he t).symm)

theorem complete (s t : D) (hne : s ≠ t) (u v : List D)
    (h : ∀ a, probe weight e k u a = probe weight e k v a) :
    profile weight k u = profile weight k v := by
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | cons b w => exact False.elim (distinct weight e k s t hne b w h)
  | cons b w =>
    cases v with
    | nil => exact False.elim (distinct weight e k s t hne b w (fun a => (h a).symm))
    | cons c z =>
      obtain ⟨x,hx⟩ := last_some weight k b w
      obtain ⟨y,hy⟩ := last_some weight k c z
      funext a
      have ha := h a
      rw [observe,observe,hx,hy] at ha
      apply Prod.ext
      · rw [hx,hy]; exact congrArg some (Prod.mk.inj ha).1
      · exact (Prod.mk.inj ha).2

theorem contexts (s t : D) (hne : s ≠ t) (u v : List D) :
    (∀ a, probe weight e k u a = probe weight e k v a) ↔
      ∀ x y, out weight e k (x++u++y) = out weight e k (x++v++y) := by
  constructor
  · intro h x y
    have eq := complete weight e k s t hne u v h
    have he : profile weight k (x++u++y) = profile weight k (x++v++y) := by
      simp only [join,eq]
    have z := congrFun he none
    unfold profile at z
    simp only [out,z]
  · intro h a
    simpa only [probe,List.append_nil] using h a.toList []

theorem required (s t : D) (hne : s ≠ t) {A B : Type}
    (l : List D → A) (b : List D → B) (reader : A → B → D × Nat)
    (ok : ∀ x y, reader (l x) (b y) = out weight e k (x++y))
    (u v : List D) (same : b u = b v) :
    profile weight k u = profile weight k v := by
  apply complete weight e k s t hne
  intro a
  simp only [probe,← ok,same]

#print axioms shift
#print axioms bounded
#print axioms from_profile
#print axioms join
#print axioms observe
#print axioms last_some
#print axioms distinct
#print axioms complete
#print axioms contexts
#print axioms required
end Contexts
