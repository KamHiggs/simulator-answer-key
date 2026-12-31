import SingleChoice

/- Select questions by original/attribute verdict changes. The pair numbers are
   an input to this proof. Check them against counts.csv and pairs.csv separately.
   Retain every original payment constraint, including unselected histories. -/
namespace VerdictFilter
open Replay Several Full Sparse
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def selected : List Nat :=
  [0, 3, 4, 5, 6, 7, 13, 14, 16, 17, 18, 20, 25, 30, 33, 34, 43, 44, 47, 48, 52,
   53, 57, 59, 61, 64, 65, 67, 70, 72, 78, 79, 80, 82, 85, 86, 89, 90, 91, 93, 95, 96]

def kept := SingleChoice.choices.filter fun q => selected.contains q.1.1
def readings := kept.map Prod.snd
def hidden : List Nat := [16, 20, 22, 24]

theorem menu :
    selected.Nodup ∧ selected.length = 42 ∧ 12 ∉ selected ∧
    kept.length = 212 ∧
    (kept.filter fun q => q.1.2.1 == 0).length = 106 ∧
    (kept.filter fun q => q.1.2.1 == 1).length = 106 ∧
    [0,8,21] ∈ readings ∧ [4,12] ∈ readings ∧ [7,12] ∈ readings ∧
    [15] ∈ readings ∧ [11,0,21] ∈ readings := by
  decide +kernel

private theorem outside (v : List Nat) (hv : v ∈ readings) :
    ∀ i ∈ v, i ∉ hidden := by
  have safe : (readings.all fun w => w.all fun i => !(hidden.contains i)) = true := by
    decide +kernel
  simpa using List.all_eq_true.mp safe v hv

private theorem sameAmount (x y : Vec) (h : ∀ i, i ∉ hidden → x i = y i)
    (v : List Nat) (hv : ∀ i ∈ v, i ∉ hidden) :
    Basket.amount x v = Basket.amount y v := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    rw [Basket.amount, Basket.amount, h i (hv i (by simp)),
      ih (fun j hj => hv j (List.mem_cons_of_mem _ hj))]

/- On feasible assignments, two complete answer lists agree exactly when
   the assignments agree outside the four unobserved coordinates. -/
theorem sameAnswers (x y : Vec) (hx : feasible usable x) (hy : feasible usable y) :
    (∀ v ∈ readings, Basket.amount x v = Basket.amount y v) ↔
    (∀ i, i ∉ hidden → x i = y i) := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5⟩ := menu
    have eq (v : List Nat) (hv : v ∈ readings) :
        Basket.amount (expand x) v = Basket.amount (expand y) v := by
      rw [normalize x hx.2.2, normalize y hy.2.2]
      exact h v hv
    have ea := eq _ h1
    have eb := eq _ h2
    have ec := eq _ h3
    have ed := eq _ h4
    have ee := eq _ h5
    simp [expand, ZeroPath.prices, Basket.amount] at ea eb ec ed ee
    have a : x 0 = y 0 := by omega
    have b : x 4 = y 4 := by omega
    have c : x 12 = y 12 := by omega
    intro i hi
    by_cases small : i < 15
    · have e : expand x i = expand y i := by simp [expand,small,a,b,c]
      rwa [normalize x hx.2.2, normalize y hy.2.2] at e
    by_cases live : i ∈ usable
    · simp [usable] at live
      simp [hidden] at hi
      rcases live with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [hx.2.1 i (by omega) live, hy.2.1 i (by omega) live]
  · exact fun h v hv => sameAmount x y h v (outside v hv)

/- Enumerate the four hidden offsets by the four base-three digits of k,
   translating each digit to a signed cent. These replace, rather than add
   to, the hidden entries of x. -/
def vary (x : Vec) (k : Fin 81) : Vec := fun i =>
  if i = 16 then ((k.val % 3 : Nat) : Int) - 1
  else if i = 20 then ((k.val / 3 % 3 : Nat) : Int) - 1
  else if i = 22 then ((k.val / 9 % 3 : Nat) : Int) - 1
  else if i = 24 then ((k.val / 27 : Nat) : Int) - 1
  else x i

theorem distinct (x : Vec) (j k : Fin 81) (h : vary x j = vary x k) : j = k := by
  have a := congrFun h 16
  have b := congrFun h 20
  have c := congrFun h 22
  have d := congrFun h 24
  simp [vary] at a b c d
  apply Fin.ext
  omega

private theorem fixed (x : Vec) (k : Fin 81) (i : Nat) (hi : i ∉ hidden) :
    vary x k i = x i := by
  simp [hidden] at hi
  simp [vary,hi]

theorem allowed (x : Vec) (hx : feasible usable x) (k : Fin 81) :
    feasible usable (vary x k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ hidden
    · simp [hidden] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp [vary] <;> omega
    rw [fixed x k i hi]
    exact hx.1 i
  · intro i hi out
    rw [fixed x k i (by simp [usable] at out; simp [hidden,out])]
    exact hx.2.1 i hi out
  · apply (conditional _).mpr
    have u := (conditional _).mp hx.2.2
    simpa [TwoRules.edited, vary] using u

/- This states exact coverage as well as existence. The domain of vary x
   is Fin 81, and distinct proves that no two indices give the same vector. -/
theorem exactly81 (x : Vec) (hx : feasible usable x) (y : Vec) :
    (feasible usable y ∧ ∀ v ∈ readings, Basket.amount y v = Basket.amount x v) ↔
    ∃ k : Fin 81, y = vary x k := by
  constructor
  · rintro ⟨hy, same⟩
    have eq := (sameAnswers y x hy hx).mp same
    have a := hy.1 16
    have b := hy.1 20
    have c := hy.1 22
    have d := hy.1 24
    let code := (y 16 + 1 + 3 * (y 20 + 1) + 9 * (y 22 + 1) + 27 * (y 24 + 1)).toNat
    refine ⟨⟨code, by unfold code; omega⟩, ?_⟩
    funext i
    by_cases hi : i ∈ hidden
    · simp [hidden] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp [vary,code] <;> omega
    rw [fixed x _ i hi]
    exact eq i hi
  · rintro ⟨k, rfl⟩
    have hy := allowed x hx k
    exact ⟨hy, (sameAnswers _ _ hy hx).mpr (fixed x k)⟩

/- Full.feasible uses the replay equations. The original adjustments on both
   sides, including the other 56 histories, are preserved as well. -/
theorem allPayments (x : Vec) (hx : feasible usable x) :
    ∀ r ∈ archive, Basket.amount x r.2.2.dropLast = 0 := by
  intro r hr
  have e := originalZero x r hr
  change Basket.amount (expand x) r.2.2.dropLast = 0 at e
  rwa [normalize x hx.2.2] at e

private theorem zeroAmount (v : List Nat) : Basket.amount Witness12.zero v = 0 := by
  induction v with
  | nil => rfl
  | cons i v ih => rw [Basket.amount, ih, Int.add_zero]; rfl

theorem zeroAnswers (y : Vec) :
    (feasible usable y ∧ ∀ v ∈ readings, Basket.amount y v = 0) ↔
    ∃ k : Fin 81, y = vary Witness12.zero k := by
  have hz := (Witness12.admissible usable (by decide)).2.1
  simpa only [zeroAmount] using exactly81 Witness12.zero hz y

theorem adaptive {α : Type} (t : Plan α) (legal : ∀ v ∈ branch t, v ∈ readings)
    (k : Fin 81) : direct (vary Witness12.zero k) t = direct Witness12.zero t := by
  have h := ((zeroAnswers _).mpr ⟨k, rfl⟩).2
  induction t with
  | leaf _ => rfl
  | ask v f ih =>
    simp only [direct, h v (legal v (by simp [branch])), zeroAmount]
    exact ih 0 (fun w hw => legal w (List.mem_cons_of_mem _ hw))

#print axioms menu
#print axioms sameAnswers
#print axioms distinct
#print axioms allowed
#print axioms exactly81
#print axioms allPayments
#print axioms zeroAnswers
#print axioms adaptive
end VerdictFilter
