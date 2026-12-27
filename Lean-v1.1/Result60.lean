import WShape
import Vertices
noncomputable section
namespace Golden.Sep

theorem upper60 {X : Set P} (fin : X.Finite) {r : ℝ} (hr : 0 < r)
    (hs : Separated X r) (ht : Three X r) : Trans X (phi*r) := by
  rw [vertex_trans fin (mul_pos phip hr).le,
    trans_strip (fin.subset (vertex_sub X)) (mul_pos phip hr).le,show 2*(phi*r) = phi*(2*r) by ring]
  by_contra h
  exact h (regular_strip (Sep.classify (fin.subset (vertex_sub X)) hr hs
    (vertex_exposed X) (vertex_three ht) (if_no_strip h)))

theorem equality60 {X : Set P} (fin : X.Finite) {r : ℝ} (hr : 0 < r)
    (hs : Separated X r) (ht : Three X r) : Critical X r ↔ Regular (hullVertices X) (2*r) := by
  rw [vertex_critical fin hr]
  have f := fin.subset (vertex_sub X)
  exact ⟨fun h => Sep.classify f hr hs (vertex_exposed X) (vertex_three ht)
    (critical_wide f hr h),regular_critical f hr⟩

def Valid60 (l : ℝ) := 0 ≤ l ∧ ∀ (X : Set P), X.Finite → ∀ r : ℝ, 0 < r →
  Separated X r → Three X r → Trans X (l*r)

theorem golden60 : IsLeast {l | Valid60 l} ((1+Real.sqrt 5)/2) := by
  constructor
  · rw [← phi_def]
    exact ⟨phip.le,fun _ fin _ hr hs ht => upper60 fin hr hs ht⟩
  intro l hl
  exact golden_ratio.2 (show Valid l from ⟨hl.1,fun X f r hr hs ht =>
    hl.2 X f r hr (apart_separated hs) ht⟩)

#print axioms upper60
#print axioms equality60
#print axioms golden60
#print axioms classify
#print axioms vertex_trans
#print axioms vertex_critical
#print axioms check_ok
#print axioms cycle_bad
