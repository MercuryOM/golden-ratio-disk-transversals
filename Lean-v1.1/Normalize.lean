import Frame
noncomputable section
namespace Golden

def Regular (X : Set P) (w : ℝ) := ∃ f : P → P, Frame w stdU f ∧ f '' X = {p | pent p}

lemma Frame.injective {w u : ℝ} {f : P → P} (h : Frame w u f) : Function.Injective f := by
  intro p q hq
  by_contra e
  have z := h.lengths p q
  rw [hq] at z
  have t : d u (f q) (f q) = 0 := by simp [d]
  exact (mul_pos h.scale (dpos e)).ne' (z.symm.trans t)

def Centered (Y : Set P) (u : ℝ) :=
  (0,0) ∈ Y ∧ (1,0) ∈ Y ∧ Diameter Y u
lemma get_frame {X : Set P} (fin : X.Finite) {w : ℝ} (hw : 0 < w)
    (ex : ∃ p ∈ X, ∃ q ∈ X, p ≠ q) : ∃ u f, Frame w u f ∧ Centered (f '' X) u := by
  obtain ⟨a,ha,b,hb,hne⟩ := ex
  obtain ⟨⟨o,e⟩,⟨ho,he⟩,h⟩ := maximum (fin.prod fin) ⟨(a,b),ha,hb⟩ (fun v => d 1 v.1 v.2)
  have t : 0 < d 1 o e := (dpos hne).trans_le (h (a,b) ⟨ha,hb⟩)
  have ne : o ≠ e := by intro he';rw [he'] at t;simp [d] at t
  obtain ⟨g,go,ge⟩ := axes_frame o e ne hw
  refine ⟨_,_,g,⟨o,ho,go⟩,⟨e,he,ge⟩,?_⟩
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  rw [g.lengths]
  have h1 : d 1 p q ≤ d 1 o e := h (p,q) ⟨hp,hq⟩
  apply (mul_le_mul_of_nonneg_left h1 g.scale.le).trans
  exact le_of_eq (by field_simp)

def refl (s t : Bool) (p : P) : P :=
  (if s then 1-p.1 else p.1,if t then -p.2 else p.2)
lemma refl_d (s t : Bool) (u : ℝ) (p q : P) : d u (refl s t p) (refl s t q) = d u p q := by
  simp only [refl,d];split_ifs <;> ring

lemma orient {X : Set P} (fin : X.Finite) {w u : ℝ} {f : P → P}
    (hf : Frame w u f) (h : Centered (f '' X) u) :
    ∃ g, Frame w u g ∧ Centered (g '' X) u ∧
      ∃ c ∈ g '' X, c.1 ≤ 1/2 ∧ ∀ p ∈ g '' X, |p.2| ≤ c.2 := by
  classical
  obtain ⟨c,hc,hmax⟩ := maximum (fin.image f) ⟨_,h.1⟩ (fun p => |p.2|)
  let s := decide (1/2 < c.1)
  let t := decide (c.2 < 0)
  have r : Function.Surjective (refl s t) := fun p => ⟨refl s t p,by
    simp only [refl];split_ifs <;> simp⟩
  have hc' : (refl s t c).1 ≤ 1/2 := by
    simp only [refl,s,decide_eq_true_eq];split <;> linarith
  have hy : (refl s t c).2 = |c.2| := by
    simp only [refl,t,decide_eq_true_eq];split
    · exact (abs_of_neg (by assumption)).symm
    · exact (abs_of_nonneg (by linarith)).symm
  refine ⟨refl s t ∘ f,⟨hf.width,hf.pos,r.comp hf.onto,fun p q => (refl_d s t u _ _).trans (hf.lengths p q)⟩,?_⟩
  rw [Set.image_comp]
  have hz := Set.mem_image_of_mem (refl s t) h.1
  have he := Set.mem_image_of_mem (refl s t) h.2.1
  refine ⟨⟨?_,?_,?_⟩,_,Set.mem_image_of_mem _ hc,hc',?_⟩
  · cases s
    · exact ⟨_,h.1,by simp [refl]⟩
    · exact ⟨_,h.2.1,by simp [refl]⟩
  · cases s
    · exact ⟨_,h.2.1,by simp [refl]⟩
    · exact ⟨_,h.1,by simp [refl]⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    rw [refl_d];exact h.2.2 p hp q hq
  · rintro _ ⟨p,hp,rfl⟩
    rw [hy];simp only [refl];split <;> simpa using hmax p hp

theorem classify {X : Set P} (fin : X.Finite) {r : ℝ} (hr : 0 < r)
    (hs : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → (2*r)^2 ≤ d 1 p q)
    (ht : Three X r) (hw : W X 1 (phi*(2*r))) : Regular X (2*r) := by
  have ex : ∃ p ∈ X, ∃ q ∈ X, p ≠ q := by
    obtain ⟨p,hp,q,hq,h⟩ := hw 0 1 (by norm_num)
    exact ⟨p,hp,q,hq,fun e => by rw [e,sub_self] at h;norm_num at h;exact (mul_pos phip (by positivity : 0 < 2*r)).not_ge h⟩
  obtain ⟨u,f,hf,h⟩ := get_frame fin (show 0 < 2*r by positivity) ex
  obtain ⟨g,hg,⟨ho,he,hd⟩,c,hc,cx,hy⟩ := orient fin hf h
  have gap : Gap (g '' X) u := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne
    rw [hg.lengths]
    exact le_trans (le_of_eq (div_mul_cancel₀ u (sq_pos_of_pos hg.width).ne').symm)
      (mul_le_mul_of_nonneg_left (hs p hp q hq (ne ∘ congrArg g)) hg.scale.le)
  have tr : Triangles (g '' X) u := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ _ ⟨s,hss,rfl⟩
    exact (hg.tri p q s).mpr (three_area hr.le ht p hp q hq s hss)
  have wide := (hg.wide X phi).mpr hw
  obtain ⟨a,ha,hm⟩ := maximum (fin.image g) ⟨_,ho⟩ (fun p => -p.2)
  have ext (p : P) (hp : p ∈ g '' X) : 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ a.2 ≤ p.2 ∧ p.2 ≤ c.2 := by
    have h1 := hd p hp _ ho
    have h2 := hd p hp _ he
    simp only [d,sub_zero] at h1 h2
    have h3 := mul_nonneg hg.pos.le (sq_nonneg p.2)
    exact ⟨by nlinarith,by nlinarith,neg_le_neg_iff.mp (hm p hp),(le_abs_self p.2).trans (hy p hp)⟩
  have cy : c.2 ≤ 1 := by
    have t := tr _ ho _ he _ hc
    have h1 := hd _ ho _ hc
    have h2 := hd _ he _ hc
    simp only [triOK,one_pow,one_mul] at t
    have e1 : d u (0,0) (1,0) = 1 := by simp [d]
    have e2 : area (0,0) (1,0) c = c.2 := by simp [area]
    rw [e1,e2] at t
    rcases t with z|z|z <;> nlinarith
  obtain ⟨a',b',c',box⟩ := boxed hg.pos hd gap tr wide ho he hc ha ext
    ((neg_le_abs _).trans (hy a ha)) cx cy
  obtain ⟨rfl',shape⟩ := unique hg.pos hd tr wide box
  subst u
  exact ⟨g,hg,Set.ext shape⟩

