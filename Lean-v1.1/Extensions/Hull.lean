import Vertices
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section
namespace Golden.Sep
open Set
lemma exposed_extreme {X : Set P} {p : P} (h : p ∈ hullVertices X) :
    p ∈ (convexHull ℝ X).extremePoints ℝ := by
  obtain ⟨hp,x,y,h⟩ := h
  let A := {q | q = p ∨ dot x y q < dot x y p}
  have cv : Convex ℝ A := by
    intro a ha b hb s t hs ht st
    have eq : dot x y (s • a + t • b) = s*dot x y a + t*dot x y b := by
      simp [dot];ring
    change _ = p ∨ dot x y _ < dot x y p
    rcases hs.eq_or_lt with e|h1
    · have et : t=1 := by linarith
      simpa [← e,et] using (show b=p ∨ _ from hb)
    rcases ht.eq_or_lt with e|h2
    · have es : s=1 := by linarith
      simpa [← e,es] using (show a=p ∨ _ from ha)
    have stp := congrArg (fun z : ℝ => z*dot x y p) st
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · left;rw [← add_smul,st,one_smul]
    all_goals right;rw [eq];nlinarith [stp]
  have sub : convexHull ℝ X ⊆ A := convexHull_min (fun q hq => or_iff_not_imp_left.mpr (h q hq)) cv
  rw [mem_extremePoints_iff_left]
  refine ⟨subset_convexHull ℝ X hp,?_⟩
  rintro a ha b hb ⟨s,t,hs,ht,st,e⟩
  rcases sub ha with e'|h1
  · exact e'
  have h2 : dot x y b ≤ dot x y p := (sub hb).elim (fun v => le_of_eq (congrArg _ v)) le_of_lt
  have eq : dot x y (s • a + t • b) = s*dot x y a + t*dot x y b := by simp [dot];ring
  rw [e] at eq
  exfalso;nlinarith [congrArg (fun z : ℝ => z*dot x y p) st]

lemma extreme_iff {X : Set P} (fin : X.Finite) :
    hullVertices X = (convexHull ℝ X).extremePoints ℝ := by
  refine Set.Subset.antisymm (fun _ h => exposed_extreme h) ?_
  intro p hp
  have hpX := extremePoints_convexHull_subset hp
  have disj : p ∉ convexHull ℝ (X \ {p}) := by
    have h := ((convex_convexHull ℝ X).mem_extremePoints_iff_convex_sdiff.mp hp).2
    have sub : X \ {p} ⊆ convexHull ℝ X \ {p} := Set.sdiff_subset_sdiff_left (subset_convexHull ℝ X)
    exact fun e => (convexHull_min sub h e).2 rfl
  have comp : IsCompact (convexHull ℝ (X \ {p})) := (fin.sdiff).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨f,u,h,hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    comp.isClosed disj
  have t (q : P) : dot (f (1,0)) (f (0,1)) q = f q := by
    have v : q.1 • ((1,0):P) + q.2 • ((0,1):P) = q := by ext <;> simp
    calc
      _ = f (q.1 • ((1,0):P) + q.2 • ((0,1):P)) := by rw [map_add,map_smul,map_smul];simp [dot];ring
      _ = _ := congrArg f v
  refine ⟨hpX,f (1,0),f (0,1),fun q hq ne => ?_⟩
  rw [t,t];exact (h _ (subset_convexHull ℝ _ (show q ∈ X \ {p} from ⟨hq,ne⟩))).trans hu

lemma hull_eq {X : Set P} (fin : X.Finite) :
    convexHull ℝ (hullVertices X) = convexHull ℝ X := by
  refine Set.Subset.antisymm (convexHull_mono (vertex_sub X)) (convexHull_min ?_ (convex_convexHull _ _))
  intro p hp
  by_contra h
  have comp : IsCompact (convexHull ℝ (hullVertices X)) :=
    (fin.subset (vertex_sub X)).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) comp.isClosed h
  have t (q : P) : dot (f (1,0)) (f (0,1)) q = f q := by
    have v : q.1 • ((1,0):P) + q.2 • ((0,1):P) = q := by ext <;> simp
    calc
      _ = f (q.1 • ((1,0):P) + q.2 • ((0,1):P)) := by rw [map_add,map_smul,map_smul];simp [dot];ring
      _ = _ := congrArg f v
  obtain ⟨q,hq,high⟩ := support_vertex fin ⟨p,hp⟩ (f (1,0)) (f (0,1))
  have a := high p hp
  rw [t,t] at a
  exact (hf q (subset_convexHull ℝ _ hq)).not_ge (hu.le.trans a)

theorem spacing_iff {X : Set P} (fin : X.Finite) (r : ℝ) :
    Separated X r ↔ ∀ p ∈ (convexHull ℝ X).extremePoints ℝ,
      ∀ q ∈ (convexHull ℝ X).extremePoints ℝ, p ≠ q → (3/5*(2*r))^2 ≤ d 1 p q := by
  unfold Separated;rw [extreme_iff fin]

#print axioms extreme_iff
#print axioms hull_eq
#print axioms spacing_iff

