import Std

/- Signed sums on two disjoint pairs of coordinates. Data extraction is external.
   The upper bound follows from Basket.extended on the payment parameterization. -/
namespace Four

inductive Query where
  | az (p q : Int)
  | bc (p q : Int)

open Query
structure State where
  a : Int
  b : Int
  c : Int
  z : Int

def small (x : Int) := -1 ≤ x ∧ x ≤ 1
def valid (w : State) : Prop :=
  small w.a ∧ small w.b ∧ small w.c ∧ small w.z ∧
  (w.a ≠ 0 ∨ w.b ≠ 0 ∨ w.c ≠ 0 ∨ w.z ≠ 0)

def legal : Query → Prop
  | az p q | bc p q => small p ∧ small q

def ask (w : State) : Query → Int
  | az p q => p*w.a + q*w.z
  | bc p q => p*w.b + q*w.c

theorem perpendicular (p q : Int) (h : small p ∧ small q) :
    ∃ x y : Int, small x ∧ small y ∧ (x ≠ 0 ∨ y ≠ 0) ∧ p*x + q*y = 0 := by
  by_cases h0 : p = 0 ∧ q = 0
  · exact ⟨1,0,by simp [small],by simp [small],by decide,by simp [h0.1]⟩
  · refine ⟨q,-p,h.2,?_,?_,?_⟩
    · unfold small at *
      omega
    · omega
    · rw [Int.mul_neg, Int.mul_comm q p]
      omega

theorem loneAZ (p q : Int) (h : legal (az p q)) :
    ∃ w, valid w ∧ ask w (az p q) = 0 ∧ ∀ i j, ask w (bc i j) = 0 := by
  obtain ⟨u,v,hu,hv,hn,he⟩ := perpendicular p q h
  exact ⟨⟨u,0,0,v⟩,⟨hu,by simp [small],by simp [small],hv,by simp only; omega⟩,he,by simp [ask]⟩

theorem loneBC (p q : Int) (h : legal (bc p q)) :
    ∃ w, valid w ∧ ask w (bc p q) = 0 ∧ ∀ i j, ask w (az i j) = 0 := by
  obtain ⟨u,v,hu,hv,hn,he⟩ := perpendicular p q h
  exact ⟨⟨0,u,v,0⟩,⟨by simp [small],hu,hv,by simp [small],by simp only; omega⟩,he,by simp [ask]⟩

theorem three (f g h : Query) (hf : legal f) (hg : legal g) (hh : legal h) :
    ∃ w, valid w ∧ ask w f = 0 ∧ ask w g = 0 ∧ ask w h = 0 := by
  cases f <;> cases g <;> cases h
  · obtain ⟨w,v,_,e⟩ := loneBC 0 0 (by simp [legal, small])
    exact ⟨w,v,e _ _,e _ _,e _ _⟩
  · obtain ⟨w,v,z,e⟩ := loneBC _ _ hh
    exact ⟨w,v,e _ _,e _ _,z⟩
  · obtain ⟨w,v,z,e⟩ := loneBC _ _ hg
    exact ⟨w,v,e _ _,z,e _ _⟩
  · obtain ⟨w,v,z,e⟩ := loneAZ _ _ hf
    exact ⟨w,v,z,e _ _,e _ _⟩
  · obtain ⟨w,v,z,e⟩ := loneBC _ _ hf
    exact ⟨w,v,z,e _ _,e _ _⟩
  · obtain ⟨w,v,z,e⟩ := loneAZ _ _ hg
    exact ⟨w,v,e _ _,z,e _ _⟩
  · obtain ⟨w,v,z,e⟩ := loneAZ _ _ hh
    exact ⟨w,v,e _ _,e _ _,z⟩
  · obtain ⟨w,v,_,e⟩ := loneAZ 0 0 (by simp [legal, small])
    exact ⟨w,v,e _ _,e _ _,e _ _⟩

theorem adaptive (f : Query) (g : Int → Query) (h : Int → Int → Query)
    (hf : legal f) (hg : legal (g 0)) (hh : legal (h 0 0)) :
    ∃ w, valid w ∧ ask w f = 0 ∧ ask w (g (ask w f)) = 0 ∧
      ask w (h (ask w f) (ask w (g (ask w f)))) = 0 := by
  obtain ⟨w,hw,e1,e2,e3⟩ := three f (g 0) (h 0 0) hf hg hh
  refine ⟨w,hw,e1,?_,?_⟩
  · rwa [e1]
  · rwa [e1,e2]

#print axioms adaptive
end Four
