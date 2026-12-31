import Data

/- Conditional on the labels and price distinctions in Data. No raw files or simulation in Lean. -/
namespace Replay
open Four
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def recorded := archive.filter (fun r => r.2.1 == 0)
def put (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: t => if i ≤ j then i :: j :: t else j :: put i t
def inside : List Nat → List Nat
  | [] => []
  | i :: t => if i < 15 then put i (inside t) else inside t
def rule1 (r : Entry) := inside r.2.2.dropLast
def rule2 (r : Entry) := inside r.2.2
def support (v : List Nat) : Shared.Row := (inside v, v.contains 22)
def tests (r : Entry) := r.2.2.map fun i => support (r.2.2.erase i)
def offered (rows : List Entry) := rows.flatMap tests

theorem counts : recorded.length = 70 ∧ archive.length = 156 ∧
    (offered recorded).length = 182 ∧ (offered archive).length = 412 := by decide +kernel

theorem original : (archive.all fun r => !(r.2.2.dropLast.contains 22)) = true ∧
    ((archive.filter fun r => r.2.2.contains 22).map fun r => (r.1, r.2.1)) =
      [(1,0), (26,0), (40,0), (50,0), (54,0)] := by decide +kernel

private theorem liftAll {α : Type} [BEq α] [LawfulBEq α] {s t : List α}
    (h : s.all t.contains = true) : ∀ a ∈ s, a ∈ t :=
  fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)

private theorem sub (f : Entry → List Nat)
    (h : (archive.map f).all (recorded.map f).contains = true) (q : List Nat) :
    q ∈ archive.map f ↔ q ∈ recorded.map f := by
  refine ⟨liftAll h q, ?_⟩
  intro hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  exact List.mem_map.mpr ⟨r,(List.mem_filter.mp hr).1,rfl⟩

theorem payments (q : List Nat) :
    (q ∈ archive.map rule1 ↔ q ∈ recorded.map rule1) ∧
    (q ∈ archive.map rule2 ↔ q ∈ recorded.map rule2) := by
  exact ⟨sub rule1 (by decide +kernel) q, sub rule2 (by decide +kernel) q⟩

theorem legalAll : ∀ r ∈ offered archive, r ∈ Shared.allowed :=
  liftAll (by decide +kernel)
theorem complete : ∀ r ∈ Shared.allowed, r ∈ offered recorded :=
  liftAll (by decide +kernel)
theorem incl (r : Shared.Row) (hr : r ∈ offered recorded) : r ∈ offered archive := by
  obtain ⟨e, he, ht⟩ := List.mem_flatMap.mp hr
  exact List.mem_flatMap.mpr ⟨e, (List.mem_filter.mp he).1, ht⟩
theorem exactFamily (r : Shared.Row) :
    (r ∈ offered archive ↔ r ∈ Shared.allowed) ∧
    (r ∈ offered recorded ↔ r ∈ Shared.allowed) :=
  ⟨⟨legalAll r, fun h => incl r (complete r h)⟩, ⟨fun h => legalAll r (incl r h),complete r⟩⟩

theorem recordedFour :
    ([0,8],true) ∈ offered recorded ∧ ([7,12],false) ∈ offered recorded ∧
    ([4,12],false) ∈ offered recorded ∧ ([0,11],true) ∈ offered recorded := by
  obtain ⟨a,b,c,d⟩ := Shared.attainable
  exact ⟨complete _ a,complete _ b,complete _ c,complete _ d⟩

theorem obstruction (f : Shared.Row) (g : Int → Shared.Row) (h : Int → Int → Shared.Row)
    (hf : f ∈ offered recorded) (hg : g 0 ∈ offered recorded) (hh : h 0 0 ∈ offered recorded) :
    ∃ w, valid w ∧ TwoRules.edited (ZeroPath.prices (w.a,w.b,w.c)) ∧
    (∀ i, small (ZeroPath.prices (w.a,w.b,w.c) i)) ∧
    Shared.value w f = 0 ∧ Shared.value w (g (Shared.value w f)) = 0 ∧
      Shared.value w (h (Shared.value w f) (Shared.value w (g (Shared.value w f)))) = 0 :=
  Shared.need_four f g h ((exactFamily _).2.mp hf) ((exactFamily _).2.mp hg) ((exactFamily _).2.mp hh)

/- Close the loop to the formulae in TwoRules using the actual replay support lists. -/
def one : List (List Nat) := [[],[0,8,11],[0,9,11],[0,11],[1,9,11],[1,10,11],[2],[3],[4,7],
  [4,7,12,14],[4,7,13,14],[5],[6],[8]]
def two : List (List Nat) := [[],[0,8,11],[0,9,11],[1,9,11],[1,10,11],[2,5],[2,6],[3],
  [4,7,12],[4,7,12,14],[4,7,13],[4,7,13,14],[8]]
def cancels (x : Nat → Int) (l : List (List Nat)) := ∀ q ∈ l, Basket.amount x q = 0
private theorem equiv (x : Nat → Int) (s t : List (List Nat))
    (a : s.all t.contains = true) (b : t.all s.contains = true) : cancels x s ↔ cancels x t :=
  ⟨fun h q hq => h q (liftAll b q hq), fun h q hq => h q (liftAll a q hq)⟩

theorem conditional (x : Nat → Int) :
    cancels x (recorded.map rule1) ↔ TwoRules.edited x := by
  rw [equiv x (recorded.map rule1) one (by decide +kernel) (by decide +kernel)]
  simp [cancels, one, Basket.amount, TwoRules.edited, Int.add_assoc]

theorem every (x : Nat → Int) :
    cancels x (recorded.map rule2) ↔ TwoRules.allTargets x := by
  rw [equiv x (recorded.map rule2) two (by decide +kernel) (by decide +kernel)]
  simp [cancels, two, Basket.amount, TwoRules.allTargets, Int.add_assoc]

theorem sufficient (x y : Nat → Int) (z t : Int)
    (hx : cancels x (recorded.map rule1)) (hy : cancels y (recorded.map rule1))
    (a : Basket.amount x [0,8] + z = Basket.amount y [0,8] + t)
    (m : Basket.amount x [7,12] = Basket.amount y [7,12])
    (p : Basket.amount x [4,12] = Basket.amount y [4,12])
    (s : Basket.amount x [0,11] + z = Basket.amount y [0,11] + t) :
    z = t ∧ ∀ j, j < 15 → x j = y j := by
  apply Basket.extended x y z t ((conditional x).mp hx) ((conditional y).mp hy) a m p
  simp only [Basket.amount] at s ⊢
  omega

theorem replayMiss (f : Shared.Row) (g : Int → Shared.Row) (h : Int → Int → Shared.Row)
    (hf : f ∈ offered recorded) (hg : g 0 ∈ offered recorded) (hh : h 0 0 ∈ offered recorded) :
    ∃ w, valid w ∧ cancels (ZeroPath.prices (w.a,w.b,w.c)) (recorded.map rule1) ∧
    (∀ i, small (ZeroPath.prices (w.a,w.b,w.c) i)) ∧
    Shared.value w f = 0 ∧ Shared.value w (g (Shared.value w f)) = 0 ∧
      Shared.value w (h (Shared.value w f) (Shared.value w (g (Shared.value w f)))) = 0 := by
  obtain ⟨w, hw, he, rest⟩ := obstruction f g h hf hg hh
  exact ⟨w, hw, (conditional _).mpr he, rest⟩

#print axioms conditional
#print axioms every
#print axioms sufficient
#print axioms replayMiss
#print axioms counts
#print axioms original
#print axioms payments
#print axioms exactFamily
#print axioms recordedFour
#print axioms obstruction
end Replay
