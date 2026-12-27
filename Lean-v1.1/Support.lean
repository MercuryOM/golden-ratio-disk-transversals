import Upper
noncomputable section
namespace Golden

lemma std_pos : 0 < stdU := by unfold stdU;linarith [ku]
lemma std_short : stdU < k^2 := by unfold stdU;linarith [ksq,ku]
lemma std_small : stdU < 1 := by unfold stdU;linarith [kl]
lemma power3 : k^3+k^2=k := by linear_combination k * ksq
lemma power4 : k^4+k^3=k^2 := by linear_combination k^2 * ksq

lemma support (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let z := phi*Real.sqrt (stdU*x^2+y^2)
    z ≤ x ∨ z ≤ phi/2*x+y ∨ z ≤ k/2*x+phi*y := by
  intro z
  have hp := phip
  have hk : 0 < k := by linarith [kl]
  have zz : z^2 = ((3+k)/4)*x^2+(2+k)*y^2 := by
    unfold z
    rw [mul_pow,Real.sq_sqrt (by have := std_pos; positivity),phisq]
    unfold stdU;linear_combination -x^2/4 * ksq
  by_cases lo : y ≤ (1-k)/2*x
  · left
    apply le_of_sq_le_sq _ hx
    have h : phi*y ≤ k/2*x := by
      unfold phi at *
      nlinarith only [mul_le_mul_of_nonneg_left lo hp.le,congrArg (fun z : ℝ => x*z) ksq]
    have t := pow_le_pow_left₀ (mul_nonneg hp.le hy) h 2
    rw [mul_pow,phisq] at t
    linarith only [zz,t,congrArg (fun z : ℝ => x^2*z) ksq]
  by_cases hi : y ≤ phi/2*x
  · right;left
    apply le_of_sq_le_sq _ (by positivity)
    have h := mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr (le_of_not_ge lo))) (sub_nonneg.mpr hi)
    unfold phi at *
    nlinarith only [h,zz,congrArg (fun z : ℝ => x^2*z) ksq,congrArg (fun z : ℝ => x^2*z) power3]
  right;right
  apply le_of_sq_le_sq _ (by positivity)
  have h := mul_le_mul_of_nonneg_right (le_of_not_ge hi) hx
  unfold phi at *
  nlinarith only [h,zz,congrArg (fun z : ℝ => x^2*z) ksq,congrArg (fun z : ℝ => x*y*z) ksq,
    congrArg (fun z : ℝ => y^2*z) ksq]

def vertices : Set P := {p | pent p}
lemma pent_wide : W vertices stdU phi := by
  intro x y _
  by_contra! h
  have h0 : (0,0) ∈ vertices := .inl rfl
  have h1 : (1,0) ∈ vertices := .inr (.inl rfl)
  have hf : F ∈ vertices := .inr (.inr (.inl rfl))
  have hb : B ∈ vertices := .inr (.inr (.inr (.inl rfl)))
  have hc : C ∈ vertices := .inr (.inr (.inr (.inr rfl)))
  have g := support |x| |y| (abs_nonneg _) (abs_nonneg _)
  simp only [sq_abs] at g
  have t1 := h _ h1 _ h0;have t2 := h _ h0 _ h1
  have t3 := h _ hb _ h0;have t4 := h _ h0 _ hb
  have t5 := h _ hc _ h1;have t6 := h _ h1 _ hc
  have t7 := h _ hb _ hf;have t8 := h _ hf _ hb
  have t9 := h _ hc _ hf;have t10 := h _ hf _ hc
  simp only [dot,B,C,F,phi] at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 g
  rcases le_total 0 x with a|a <;> rcases le_total 0 y with b|b <;>
    first | rw [abs_of_nonneg a,abs_of_nonneg b] at g
          | rw [abs_of_nonneg a,abs_of_nonpos b] at g
          | rw [abs_of_nonpos a,abs_of_nonneg b] at g
          | rw [abs_of_nonpos a,abs_of_nonpos b] at g
  all_goals rcases g with g|g|g <;> linarith
lemma regular_wide {X : Set P} {w : ℝ} (h : Regular X w) : W X 1 (phi*w) := by
  obtain ⟨f,hf,hx⟩ := h
  apply (hf.wide _ _).mp
  rw [hx];exact pent_wide
lemma wide_not_strip {X : Set P} {v w : ℝ} (h : W X 1 w) (hv : v < w) : ¬Strip X v := by
  rintro ⟨x,y,hn,g⟩
  obtain ⟨p,hp,q,hq,w'⟩ := h x y (by simpa using hn)
  rw [one_mul] at w'
  exact (mul_lt_mul_of_pos_right hv (Real.sqrt_pos.mpr hn)).not_ge (w'.trans (g p hp q hq))
