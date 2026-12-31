import Without

/- Keep every question tagged with (pair, side, final target) through the
   deletion, including positions that give identical observations. -/
namespace SingleChoice
open Several Replay Full Sparse Witness12
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

abbrev Choice := (Nat × Nat × Nat) × List Nat

def choices : List Choice :=
  archive.flatMap fun r => r.2.2.map fun i => ((r.1, r.2.1, i), r.2.2.erase i)

def kept : List Choice := choices.filter fun q => q.1 != (12, 0, 3)
def readings : List (List Nat) := kept.map Prod.snd

theorem menu :
    choices.map Prod.snd = moves archive ∧
    choices.length = 412 ∧
    choices.filter (fun q => q.1 == (12, 0, 3)) = [((12, 0, 3), [24])] ∧
    kept.length = 411 ∧
    ((12, 0, 24), [3]) ∈ kept ∧
    Basket.amount oneCent [24] = 1 ∧ Basket.amount zero [24] = 0 := by
  decide +kernel

theorem allZero (v : List Nat) (hv : v ∈ readings) :
    Basket.amount oneCent v = 0 ∧ Basket.amount zero v = 0 := by
  have h : (readings.all fun w =>
    Basket.amount oneCent w == 0 && Basket.amount zero w == 0) = true := by
    decide +kernel
  simpa using List.all_eq_true.mp h v hv

/- It suffices to restrict questions on the all-zero path. Every allowed
   observation takes both executions to the same child of the tree. -/
theorem indistinguishable {α : Type} (t : Plan α)
    (legal : ∀ v ∈ branch t, v ∈ readings) :
    direct oneCent t = direct zero t := by
  induction t with
  | leaf _ => rfl
  | ask v f ih =>
    obtain ⟨h, g⟩ := allZero v (legal v (by simp [branch]))
    simp only [direct, h, g]
    exact ih 0 (fun w hw => legal w (List.mem_cons_of_mem _ hw))

theorem noCertificate (free : List Nat) (h : 24 ∈ free) (t : Plan Bool)
    (legal : ∀ v ∈ branch t, v ∈ readings) :
    ¬ (∀ x, feasible free x → (direct x t = true ↔ x = zero)) := by
  intro cert
  obtain ⟨p, z, ne, _⟩ := Witness12.admissible free h
  have yes := (cert zero z).mpr rfl
  have eq := (cert oneCent p).mp ((indistinguishable t legal).trans yes)
  exact ne (congrFun eq 24)

theorem noRecovery (free : List Nat) (h : 24 ∈ free) (t : Plan Vec)
    (legal : ∀ v ∈ branch t, v ∈ readings) :
    ¬ (∀ x, feasible free x → direct x t = x) := by
  intro recover
  obtain ⟨p, z, ne, _⟩ := Witness12.admissible free h
  have eq := indistinguishable t legal
  rw [recover oneCent p, recover zero z] at eq
  exact ne (congrFun eq 24)

#print axioms menu
#print axioms allZero
#print axioms indistinguishable
#print axioms noCertificate
#print axioms noRecovery
end SingleChoice
