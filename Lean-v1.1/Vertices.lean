import WFit
import Result
noncomputable section
namespace Golden.Sep

def hullVertices (X : Set P) := {p | p ∈ X ∧ Exposed X p}
lemma vertex_sub (X : Set P) : hullVertices X ⊆ X := fun _ h => h.1

lemma support_vertex {X : Set P} (fin : X.Finite) (ne : X.Nonempty) (x y : ℝ) :
    ∃ p ∈ hullVertices X, ∀ q ∈ X, dot x y q ≤ dot x y p := by
  obtain ⟨a,ha,m⟩ := maximum fin ne (dot x y)
  let face := {q | q ∈ X ∧ dot x y q = dot x y a}
  have ff : face.Finite := fin.subset (fun _ h => h.1)
  obtain ⟨p,⟨hp,eq⟩,z⟩ := maximum ff ⟨a,ha,rfl⟩ (fun q => q.1^2+q.2^2)
  have hi (q : P) (hq : q ∈ X) : dot x y q ≤ dot x y p := (m q hq).trans_eq eq.symm
  let R := fun q => (dot p.1 p.2 q-dot p.1 p.2 p)/(dot x y p-dot x y q)
  obtain ⟨b,_,h⟩ := maximum fin ne R
  refine ⟨p,⟨hp,(R b+1)*x+p.1,(R b+1)*y+p.2,?_⟩,hi⟩
  intro q hq pq
  rcases (hi q hq).eq_or_lt with e|e
  · have t := z q ⟨hq,e.trans eq⟩
    have v := dpos pq
    simp only [d,dot] at *
    linarith only [t,v,congrArg (fun t : ℝ => (R b+1)*t) e]
  · have v : R q < R b+1 := lt_of_le_of_lt (h q hq) (lt_add_one _)
    have w := (div_lt_iff₀ (sub_pos.mpr e)).mp v
    unfold dot at w ⊢;linarith only [w]

lemma vertex_strip {X : Set P} (fin : X.Finite) {w : ℝ} :
    Strip X w ↔ Strip (hullVertices X) w := by
  constructor
  · rintro ⟨x,y,hn,h⟩
    exact ⟨x,y,hn,fun p hp q hq => h p hp.1 q hq.1⟩
  · rintro ⟨x,y,hn,h⟩
    refine ⟨x,y,hn,fun p hp q hq => ?_⟩
    obtain ⟨a,ha,t⟩ := support_vertex fin ⟨p,hp⟩ x y
    obtain ⟨b,hb,s⟩ := support_vertex fin ⟨p,hp⟩ (-x) (-y)
    have v := s q hq
    have v' : dot x y b ≤ dot x y q := by unfold dot at *;linarith
    exact (sub_le_sub (t p hp) v').trans (h a ha b hb)
lemma vertex_trans {X : Set P} (fin : X.Finite) {r : ℝ} (hr : 0 ≤ r) :
    Trans X r ↔ Trans (hullVertices X) r := by
  rw [trans_strip fin hr,trans_strip (fin.subset (vertex_sub X)) hr,vertex_strip fin]
lemma vertex_critical {X : Set P} (fin : X.Finite) {r : ℝ} (hr : 0 < r) :
    Critical X r ↔ Critical (hullVertices X) r := by
  unfold Critical
  rw [vertex_trans fin (mul_pos phip hr).le]
  exact and_congr_right (fun _ => forall_congr' (fun l => forall_congr' (fun hl =>
    forall_congr' (fun _ => not_congr (vertex_trans fin (mul_nonneg hl hr.le))))))
lemma vertex_three {X : Set P} {r : ℝ} (ht : Three X r) : Three (hullVertices X) r :=
  fun p hp q hq s hs => ht p hp.1 q hq.1 s hs.1

def Separated (X : Set P) (r : ℝ) := ∀ p ∈ hullVertices X, ∀ q ∈ hullVertices X,
    p ≠ q → (3/5*(2*r))^2 ≤ d 1 p q
lemma apart_separated {X : Set P} {r : ℝ} (h : Apart X r) : Separated X r := by
  intro p hp q hq pq
  nlinarith [(apart_iff.mp h) p hp.1 q hq.1 pq]
lemma vertex_exposed (X : Set P) : ∀ p ∈ hullVertices X, Exposed (hullVertices X) p := by
  rintro p ⟨_,x,y,h⟩
  exact ⟨x,y,fun q hq => h q hq.1⟩
