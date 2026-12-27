import Normalize
noncomputable section
namespace Golden

lemma pent_y {p : P} (hp : pent p) : -k ≤ p.2 ∧ p.2 ≤ 1 := by
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> simp [F,B,C] <;> linarith [kl]

theorem regular_strip {X : Set P} {w : ℝ} (h : Regular X w) : Strip X (phi*w) := by
  obtain ⟨f,hf,hx⟩ := h
  obtain ⟨a,ha⟩ := hf.onto (0,1)
  obtain ⟨b,hb⟩ := hf.onto (0,0)
  have h1 := hf.lengths a b
  rw [ha,hb] at h1
  have h2 : d 1 a b = w^2 := by
    have t : d stdU (0,1) (0,0) = stdU := by simp [d]
    rw [t] at h1
    apply mul_left_cancel₀ hf.scale.ne'
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hf.width).ne'];exact h1.symm
  have hn : (a.1-b.1)^2+(a.2-b.2)^2 = w^2 := by simpa [d] using h2
  refine ⟨a.1-b.1,a.2-b.2,hn.symm ▸ sq_pos_of_pos hf.width,?_⟩
  intro p hp q hq
  have g (t : P) (ht : t ∈ X) : -k ≤ (f t).2 ∧ (f t).2 ≤ 1 := by
    apply pent_y;change f t ∈ {z | pent z};rw [← hx];exact ⟨t,ht,rfl⟩
  have eq (p : P) : d stdU (f p) (0,0)-d stdU (f p) (0,1) = (stdU/w^2)*(d 1 p b-d 1 p a) := by
    rw [← hb,← ha,hf.lengths,hf.lengths,mul_sub]
  have eq' : stdU*((f p).2-(f q).2) = stdU/w^2*(dot (a.1-b.1) (a.2-b.2) p - dot (a.1-b.1) (a.2-b.2) q) := by
    have e := eq p;have e' := eq q
    simp only [d,dot] at *
    linarith only [e,e']
  rw [hn,Real.sqrt_sq hf.width.le]
  apply le_of_mul_le_mul_left _ hf.scale
  rw [← eq',mul_assoc phi,← sq, mul_left_comm,div_mul_cancel₀ _ (sq_pos_of_pos hf.width).ne',mul_comm phi]
  exact mul_le_mul_of_nonneg_left (by unfold phi;linarith [(g p hp).2,(g q hq).1]) hf.pos.le

theorem upper_gap {X : Set P} (fin : X.Finite) {r : ℝ} (hr : 0 < r)
    (hs : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → (2*r)^2 ≤ d 1 p q) (ht : Three X r) :
    Trans X (phi*r) := by
  rw [trans_strip fin (mul_pos phip hr).le,show 2*(phi*r)=phi*(2*r) by ring]
  by_contra h
  exact h (regular_strip (classify fin hr hs ht (if_no_strip h)))

theorem upper {X : Set P} (fin : X.Finite) {r : ℝ} (hr : 0 < r)
    (hs : Apart X r) (ht : Three X r) : Trans X (phi*r) :=
  upper_gap fin hr (fun p hp q hq ne => ((apart_iff.mp hs) p hp q hq ne).le) ht
#print axioms upper
