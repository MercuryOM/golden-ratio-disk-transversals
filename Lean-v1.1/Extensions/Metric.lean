import Infinite
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
noncomputable section
namespace Golden
open Set
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def coord (p : P) : Plane := WithLp.toLp 2 ![p.1,p.2]
lemma coord_bij : Function.Bijective coord := by
  constructor
  · intro p q e
    exact Prod.ext (congrArg (fun z : Plane => z 0) e) (congrArg (fun z : Plane => z 1) e)
  intro v
  refine ⟨(v 0,v 1),?_⟩
  ext i
  fin_cases i <;> rfl

lemma coord_dist (p q : P) : dist (coord p) (coord q)^2 = d 1 p q := by
  simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,coord,Real.dist_eq,d]

theorem closed_disk (p : P) {r : ℝ} (hr : 0 ≤ r) :
    coord '' disk p r = Metric.closedBall (coord p) r := by
  ext v
  obtain ⟨q,rfl⟩ := coord_bij.2 v
  rw [Metric.mem_closedBall,dist_comm,
    ← sq_le_sq₀ dist_nonneg hr,coord_dist]
  simp [Set.mem_image,coord_bij.1.eq_iff,disk]

def Param (X : Set P) (r : ℝ) := ∃ o v : P, v ≠ (0,0) ∧
    ∀ p ∈ X, ∃ t : ℝ, coord (o+t • v) ∈ Metric.closedBall (coord p) r
theorem param_iff {X : Set P} {r : ℝ} (hr : 0 ≤ r) : Trans X r ↔ Param X r := by
  constructor
  · rintro ⟨x,y,a,hn,h⟩
    let o : P := (a*x/(x^2+y^2),a*y/(x^2+y^2))
    have e : dot x y o = a := by unfold dot o;dsimp;field_simp
    refine ⟨o,(-y,x),?_,?_⟩
    · intro g; simp at g;obtain ⟨rfl,rfl⟩ := g;norm_num at hn
    intro p hp
    obtain ⟨q,hq,g⟩ := h p hp
    change dot x y q = a at g
    have z : x*(q.1-o.1)+y*(q.2-o.2)=0 := by unfold dot at *;linarith
    obtain ⟨t,ht⟩ : ∃ t : ℝ, o+t • ((-y,x):P) = q := by
      by_cases hx : x = 0
      · have hy : y ≠ 0 := by intro t;rw [hx,t] at hn;norm_num at hn
        rw [hx,zero_mul,zero_add] at z
        have eq := (mul_eq_zero.mp z).resolve_left hy
        refine ⟨(o.1-q.1)/y,?_⟩
        ext <;> simp [hx] <;> first | linarith | field_simp;ring
      refine ⟨(q.2-o.2)/x,?_⟩
      ext <;> simp <;> field_simp <;> linarith
    refine ⟨t,?_⟩
    rw [ht,← closed_disk p hr]
    exact ⟨q,hq,rfl⟩
  · rintro ⟨o,v,ne,h⟩
    refine ⟨-v.2,v.1,dot (-v.2) v.1 o,?_,?_⟩
    · have t := dpos ne; simp [d] at t;linarith
    intro p hp
    obtain ⟨t,ht⟩ := h p hp
    rw [← closed_disk p hr] at ht
    obtain ⟨q,hq,e⟩ := ht
    refine ⟨q,hq,?_⟩
    rw [coord_bij.1 e]
    change dot _ _ _ = _
    simp [dot];ring

theorem five_card : vertices.ncard = 5 := by
  classical
  have e : vertices = {(0,0),(1,0),F,B,C} := by ext; simp [vertices,pent]
  rw [e]
  have h1 : ((0,0):P) ∉ ({(1,0),F,B,C}:Set P) := by
    simp [F,B,C]
  have h2 : ((1,0):P) ∉ ({F,B,C}:Set P) := by simp [F,B,C]
  have h3 : F ∉ ({B,C}:Set P) := by simp [F,B,C]; constructor <;> intro <;> linarith [kl]
  have h4 : B ∉ ({C}:Set P) := by simp [B,C];linarith [kl]
  rw [ncard_insert_of_notMem h1 (by simp),ncard_insert_of_notMem h2 (by simp),
    ncard_insert_of_notMem h3 (by simp),ncard_insert_of_notMem h4 (by simp),ncard_singleton]

theorem regular_card {X : Set P} {w : ℝ} (h : Regular X w) : X.ncard = 5 := by
  obtain ⟨f,hf,hx⟩ := h
  rw [← ncard_image_of_injective _ hf.injective,hx];exact five_card
#print axioms coord_bij
#print axioms coord_dist
#print axioms closed_disk
#print axioms param_iff
#print axioms regular_card

