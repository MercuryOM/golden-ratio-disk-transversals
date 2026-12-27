import Example
noncomputable section
namespace Golden

def model (w : ℝ) (p : P) : P := (p.1*w/Real.sqrt stdU,p.2*w)
def exampleSet (r : ℝ) : Set P := model (2*r) '' vertices
lemma model_regular {r : ℝ} (hr : 0 < r) : Regular (exampleSet r) (2*r) := by
  let w := 2*r
  have hw : 0 < w := by unfold w;positivity
  let f : P → P := fun p => (p.1*Real.sqrt stdU/w,p.2/w)
  have h := Real.sqrt_pos.mpr std_pos
  have inv (p : P) : f (model w p) = p := by
    apply Prod.ext <;> simp only [f,model] <;> field_simp
  refine ⟨f,⟨hw,std_pos,fun q => ⟨_,inv q⟩,?_⟩,?_⟩
  · intro p q
    change d stdU (f p) (f q) = stdU/w^2*d 1 p q
    simp only [f,d,← sub_div,← sub_mul,div_pow,mul_pow,Real.sq_sqrt std_pos.le]
    field_simp
  · change f '' (model w '' vertices) = vertices
    rw [Set.image_image];simp only [inv,Set.image_id']

lemma regular_valid {X : Set P} {r : ℝ} (hr : 0 < r) (h : Regular X (2*r)) :
    Apart X r ∧ Three X r := by
  obtain ⟨f,hf,hx⟩ := h
  have t (p : P) (hp : p ∈ X) : f p ∈ vertices := by
    unfold vertices;rw [← hx];exact ⟨_,hp,rfl⟩
  constructor
  · rw [apart_iff]
    intro p hp q hq ne
    have h := sep5 _ (t p hp) _ (t q hq) (hf.injective.ne ne)
    rw [hf.lengths] at h
    apply lt_of_mul_lt_mul_left _ hf.scale.le
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hf.width).ne'];exact h
  · apply area_three hr.le
    intro p hp q hq s hs pq ps qs
    exact (hf.tri _ _ _).mp (tri5 _ (t p hp) _ (t q hq) _ (t s hs)
      (hf.injective.ne pq) (hf.injective.ne ps) (hf.injective.ne qs))

def Critical (X : Set P) (r : ℝ) := Trans X (phi*r) ∧
  ∀ l : ℝ, 0 ≤ l → l < phi → ¬ Trans X (l*r)

lemma regular_critical {X : Set P} (fin : X.Finite) {r : ℝ} (hr : 0 < r) (h : Regular X (2*r)) :
    Critical X r := by
  constructor
  · rw [trans_strip fin (mul_pos phip hr).le,show 2*(phi*r)=phi*(2*r) by ring];exact regular_strip h
  · intro l hl hlt
    rw [trans_strip fin (mul_nonneg hl hr.le)]
    exact wide_not_strip (regular_wide h) (by nlinarith)

lemma critical_wide {X : Set P} (fin : X.Finite) {r : ℝ} (hr : 0 < r) (h : Critical X r) :
    W X 1 (phi*(2*r)) := by
  have ne : X.Nonempty := by
    rcases X.eq_empty_or_nonempty with e|e
    · subst X; exact (h.2 0 le_rfl phip ⟨1,0,0,by norm_num,by simp⟩).elim
    exact e
  intro x y hn
  rw [one_mul] at *
  obtain ⟨p,hp,ap⟩ := maximum fin ne (dot x y)
  obtain ⟨q,hq,aq⟩ := maximum fin ne (fun p => -dot x y p)
  refine ⟨p,hp,q,hq,?_⟩
  by_contra! bad
  let l := (dot x y p-dot x y q)/(2*r*Real.sqrt (x^2+y^2))
  have den : 0 < 2*r*Real.sqrt (x^2+y^2) := by positivity
  have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr (ap q hq)) den.le
  apply h.2 l hl ((div_lt_iff₀ den).mpr (by linarith only [bad]))
  apply (trans_strip fin (mul_nonneg hl hr.le)).mpr
  refine ⟨x,y,hn,fun a ha b hb => ?_⟩
  have e : l*(2*r*Real.sqrt (x^2+y^2)) = dot x y p-dot x y q := div_mul_cancel₀ _ den.ne'
  linarith [ap a ha,aq b hb]

theorem equality {X : Set P} (fin : X.Finite) {r : ℝ} (hr : 0 < r)
    (hs : Apart X r) (ht : Three X r) : Critical X r ↔ Regular X (2*r) :=
  ⟨fun h => classify fin hr (fun p hp q hq ne => ((apart_iff.mp hs) p hp q hq ne).le)
    ht (critical_wide fin hr h),regular_critical fin hr⟩

theorem attained {r : ℝ} (hr : 0 < r) :
    (exampleSet r).Finite ∧ Regular (exampleSet r) (2*r) ∧ Apart (exampleSet r) r ∧
    Three (exampleSet r) r ∧ Critical (exampleSet r) r := by
  have h := model_regular hr
  have fin := five_finite.image (model (2*r))
  exact ⟨fin,h,(regular_valid hr h).1,(regular_valid hr h).2,regular_critical fin hr h⟩

def Valid (l : ℝ) := 0 ≤ l ∧ ∀ (X : Set P), X.Finite → ∀ r : ℝ, 0 < r →
  Apart X r → Three X r → Trans X (l*r)

theorem golden_ratio : IsLeast {l | Valid l} ((1+Real.sqrt 5)/2) := by
  rw [← phi_def]
  refine ⟨⟨phip.le,fun _ fin _ hr hs ht => upper fin hr hs ht⟩,?_⟩
  intro l hl
  obtain ⟨fin,_,hs,ht,hc⟩ := attained (show (0:ℝ) < 1 by norm_num)
  exact le_of_not_gt (fun h => hc.2 l hl.1 h (hl.2 _ fin _ one_pos hs ht))

#print axioms golden_ratio
#print axioms attained
#print axioms equality

#print axioms upper_gap
#print axioms classify
#print axioms trans_strip
#print axioms line_hit
#print axioms apart_iff
#print axioms three_area
#print axioms area_three
#print axioms regular_valid
#print axioms regular_wide
#print axioms lengths
#print axioms Frame.wide
#print axioms Frame.tri
#print axioms unique
#print axioms Rigid.rigidity
#print axioms Cert.check_ok
#print axioms Cert.global
