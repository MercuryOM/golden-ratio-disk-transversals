import Disks
noncomputable section
namespace Golden

def PairWide (X : Set P) (u l : ℝ) :=
  ∀ a b : P, 0 < d u a b → ∃ p ∈ X, ∃ q ∈ X,
    2*l*Real.sqrt (u*d u a b) ≤ d u p b - d u p a - d u q b + d u q a

lemma pair_iff {X : Set P} {u l : ℝ} (hu : 0 < u) : W X u l ↔ PairWide X u l := by
  constructor
  · intro h a b hab
    have t : u*(a.1-b.1)^2+(u*(a.2-b.2))^2 = u*d u a b := by unfold d;ring
    obtain ⟨p,hp,q,hq,v⟩ := h (a.1-b.1) (u*(a.2-b.2)) (t.symm ▸ mul_pos hu hab)
    rw [t] at v
    refine ⟨p,hp,q,hq,?_⟩
    unfold dot at v
    simp only [d] at *;linarith only [v]
  · intro h x y hn
    let a : P := (x,y/u)
    have t : u*d u a (0,0) = u*x^2+y^2 := by simp [a,d];field_simp <;> ring
    obtain ⟨p,hp,q,hq,v⟩ := h a (0,0) (pos_of_mul_pos_right (t.symm ▸ hn) hu.le)
    have h' : d u p (0,0)-d u p a-d u q (0,0)+d u q a = 2*(dot x y p-dot x y q) := by
      simp only [d,a,dot];field_simp <;> ring
    rw [t,h'] at v
    exact ⟨p,hp,q,hq,by linarith⟩

structure Frame (w u : ℝ) (f : P → P) : Prop where
  width : 0 < w
  pos : 0 < u
  onto : Function.Surjective f
  lengths : ∀ p q : P, d u (f p) (f q) = (u/w^2)*d 1 p q

variable {w u : ℝ} {f : P → P}
lemma Frame.scale (h : Frame w u f) : 0 < u/w^2 := div_pos h.pos (sq_pos_of_pos h.width)

lemma Frame.wide (h : Frame w u f) (X : Set P) (l : ℝ) :
    W (f '' X) u l ↔ W X 1 (l*w) := by
  rw [pair_iff h.pos,pair_iff one_pos]
  have t (a b : P) : Real.sqrt (u*d u (f a) (f b)) =
      w*(u/w^2)*Real.sqrt (1*d 1 a b) := by
    rw [h.lengths]
    have wp := h.width
    have up := h.pos
    have id : u*(u/w^2*d 1 a b) = (w*(u/w^2))^2*(1*d 1 a b) := by field_simp <;> ring
    rw [id,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  constructor
  · intro g a b hab
    obtain ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,v⟩ := g (f a) (f b)
      (by rw [h.lengths];exact mul_pos h.scale hab)
    rw [t,h.lengths,h.lengths,h.lengths,h.lengths] at v
    refine ⟨p,hp,q,hq,?_⟩
    apply le_of_mul_le_mul_left _ h.scale
    linarith only [v]
  · intro g a b hab
    obtain ⟨a,rfl⟩ := h.onto a
    obtain ⟨b,rfl⟩ := h.onto b
    rw [h.lengths] at hab
    obtain ⟨p,hp,q,hq,v⟩ := g a b (pos_of_mul_pos_right hab h.scale.le)
    refine ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,?_⟩
    rw [t,h.lengths,h.lengths,h.lengths,h.lengths]
    linarith only [mul_le_mul_of_nonneg_left v h.scale.le]

lemma heron (u : ℝ) (p q r : P) :
    4*u*area p q r^2 = 4*d u p q*d u p r - (d u p q+d u p r-d u q r)^2 := by
  unfold d area;ring

lemma Frame.area_sq (h : Frame w u f) (p q r : P) :
    u*area (f p) (f q) (f r)^2 = (u/w^2)^2*area p q r^2 := by
  have t := heron u (f p) (f q) (f r)
  simp only [h.lengths] at t
  linarith only [t,congrArg (fun z : ℝ => (u/w^2)^2*z) (heron 1 p q r)]
lemma Frame.tri (h : Frame w u f) (p q r : P) :
    triOK u 1 (f p) (f q) (f r) ↔ triOK 1 w p q r := by
  have aux (a b : P) : area (f p) (f q) (f r)^2 ≤ d u (f a) (f b) ↔
      area p q r^2 ≤ w^2*d 1 a b := by
    rw [← mul_le_mul_iff_right₀ h.pos,h.area_sq,h.lengths]
    have hu := h.pos
    have hw := h.width
    field_simp
  simp only [triOK,one_pow,one_mul,aux]

def axes (o e : P) (w : ℝ) (p : P) : P :=
  (((e.1-o.1)*(p.1-o.1)+(e.2-o.2)*(p.2-o.2))/d 1 o e,
    area o e p / (Real.sqrt (d 1 o e)*w))
lemma axes_frame (o e : P) (h : o ≠ e) (hw : 0 < w) :
    Frame w (w^2/d 1 o e) (axes o e w) ∧ axes o e w o = (0,0) ∧ axes o e w e = (1,0) := by
  have hd := dpos h
  have hs := Real.sqrt_pos.mpr hd
  have t : (e.1-o.1)^2+(e.2-o.2)^2=d 1 o e := by unfold d;ring
  refine ⟨⟨hw,by positivity,?_,?_⟩,?_,?_⟩
  · intro p
    let l := Real.sqrt (d 1 o e)*w
    refine ⟨(o.1+(e.1-o.1)*p.1-(e.2-o.2)*p.2*l/d 1 o e,
      o.2+(e.2-o.2)*p.1+(e.1-o.1)*p.2*l/d 1 o e),?_⟩
    apply Prod.ext
    · simp only [axes]
      rw [div_eq_iff hd.ne']
      field_simp
      linear_combination p.1*d 1 o e * t
    · simp only [axes,area]
      rw [div_eq_iff (mul_pos hs hw).ne']
      change _ = p.2*l
      field_simp
      linear_combination p.2*l * t
  · intro p q
    have hp : Real.sqrt (d 1 o e)^2 = d 1 o e := Real.sq_sqrt hd.le
    change ((_ / d 1 o e - _ / d 1 o e)^2 + _ * (_ / _ - _ / _)^2) = _
    simp only [← sub_div,div_pow,mul_pow,hp]
    field_simp
    unfold area d
    ring
  · simp [axes,area]
  · simp only [axes,Prod.mk.injEq,area]
    constructor
    · rw [div_eq_iff hd.ne'];unfold d;ring
    · ring
