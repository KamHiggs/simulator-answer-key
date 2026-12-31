import Basket
import Four

namespace Shared
open Four Four.Query

abbrev Row := List Nat × Bool
def allowed : List Row :=
  [([], false),
   ([0, 8], false),
   ([0, 8], true),
   ([0, 8, 11], false),
   ([0, 9], false),
   ([0, 9], true),
   ([0, 9, 11], false),
   ([0, 11], false),
   ([0, 11], true),
   ([1, 9], false),
   ([1, 9, 11], false),
   ([1, 10], false),
   ([1, 10, 11], false),
   ([1, 11], false),
   ([2], false),
   ([3], false),
   ([4, 7], false),
   ([4, 7, 12], false),
   ([4, 7, 12, 14], false),
   ([4, 7, 13], false),
   ([4, 7, 13, 14], false),
   ([4, 7, 14], false),
   ([4, 12], false),
   ([4, 12, 14], false),
   ([4, 13], false),
   ([4, 13, 14], false),
   ([5], false),
   ([6], false),
   ([7, 12], false),
   ([7, 12, 14], false),
   ([7, 13], false),
   ([7, 13, 14], false),
   ([8], false),
   ([8, 11], false),
   ([8, 11], true),
   ([9, 11], false),
   ([9, 11], true),
   ([10, 11], false)]

def value (w : State) (r : Row) : Int :=
  Basket.amount (ZeroPath.prices (w.a,w.b,w.c)) r.1 + if r.2 then w.z else 0

theorem reduce (r : Row) (hr : r ∈ allowed) :
    ∃ q, legal q ∧ ∀ w, value w r = ask w q := by
  simp only [allowed, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨bc (0) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ask]
    all_goals omega
  · refine ⟨az (1) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨az (1) (1), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨az (1) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨az (1) (1), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨az (0) (1), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨az (1) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨az (1) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (1), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (1), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (-1), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (1) (1), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (1) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (1) (1), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (1) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (-1) (1), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (-1) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (-1) (1), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (-1) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨bc (0) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨az (-1) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨az (-1) (1), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨az (-1) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨az (-1) (1), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega
  · refine ⟨az (-1) (0), by simp [legal, small], ?_⟩
    intro w
    simp [value, Basket.amount, ZeroPath.prices, ask]
    all_goals omega

theorem need_four (f : Row) (g : Int → Row) (h : Int → Int → Row)
    (hf : f ∈ allowed) (hg : g 0 ∈ allowed) (hh : h 0 0 ∈ allowed) :
    ∃ w, valid w ∧ TwoRules.edited (ZeroPath.prices (w.a,w.b,w.c)) ∧
    (∀ i, small (ZeroPath.prices (w.a,w.b,w.c) i)) ∧
    value w f = 0 ∧ value w (g (value w f)) = 0 ∧
      value w (h (value w f) (value w (g (value w f)))) = 0 := by
  obtain ⟨a,ha,ea⟩ := reduce f hf
  obtain ⟨b,hb,eb⟩ := reduce (g 0) hg
  obtain ⟨c,hc,ec⟩ := reduce (h 0 0) hh
  obtain ⟨w,hw,za,zb,zc⟩ := Four.three a b c ha hb hc
  have u := (ea w).trans za
  have v := (eb w).trans zb
  refine ⟨w,hw,?_,?_,u,?_,?_⟩
  · simp [TwoRules.edited, ZeroPath.prices]
    all_goals omega
  · intro i
    unfold valid small at hw
    unfold small ZeroPath.prices
    split <;> (try dsimp only) <;> omega
  · rw [u,v]
  · rw [u,v]
    exact (ec w).trans zc

theorem attainable :
    ([0,8],true) ∈ allowed ∧ ([7,12],false) ∈ allowed ∧
    ([4,12],false) ∈ allowed ∧ ([0,11],true) ∈ allowed := by decide

theorem recover (w v : State)
    (a : value w ([0,8],true) = value v ([0,8],true))
    (b : value w ([7,12],false) = value v ([7,12],false))
    (c : value w ([4,12],false) = value v ([4,12],false))
    (z : value w ([0,11],true) = value v ([0,11],true)) : w = v := by
  cases w
  cases v
  simp [value, Basket.amount, ZeroPath.prices] at a b c z
  congr 1 <;> omega

#print axioms recover
#print axioms reduce
#print axioms need_four
#print axioms attainable
#print axioms Basket.extended
end Shared
