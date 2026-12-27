import WGlobal
import Result
noncomputable section
namespace Golden.Sep
open Cert
def Gap60 (X : Set P) (u : ℝ) := ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 9*u ≤ 25*d u p q
def config {X : Set P} {u : ℝ} (hu : 0 < u) (hd : Diameter X u) (hs : Gap60 X u) (hx : ∀ p ∈ X, Exposed X p)
    (ht : Triangles X u) (hw : W X u phi) : Sep.Config where
  X := sc '' X
  u := u
  pos := hu
  exposed := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨x,y,exp⟩ := hx p hp
    refine ⟨x,y,?_⟩
    rintro _ ⟨q,hq,rfl⟩ ne
    rw [dot_sc,dot_sc]
    exact mul_lt_mul_of_pos_left (exp q hq (ne ∘ congrArg sc)) spos
  diam := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    rw [d_sc]; exact mul_le_of_le_one_right (sq_nonneg _) (hd p hp q hq)
  sep := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne
    rw [d_sc]
    linarith only [mul_le_mul_of_nonneg_left (hs p hp q hq (ne ∘ congrArg sc)) (sq_nonneg (S:ℝ))]
  triples := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ _ ⟨r,hr,rfl⟩
    have h := ht p hp q hq r hr
    simp only [triOK,a_sc,d_sc,mul_pow,one_pow,one_mul] at *
    rcases h with h|h|h
    · left;nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ((S:ℝ)^2))]
    · right;left;nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ((S:ℝ)^2))]
    · right;right;nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ((S:ℝ)^2))]
  wide := by
    intro x y hx
    obtain ⟨p,hp,q,hq,w⟩ := hw x y hx
    refine ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,?_⟩
    rw [dot_sc,dot_sc,← mul_sub]
    have hm : (M:ℝ) < S*phi := by norm_num [M,S,phi];linarith [kl]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left w spos.le)
    rw [← mul_assoc];exact mul_lt_mul_of_pos_right hm (Real.sqrt_pos.mpr hx)

lemma near_box {X : Set P} {u : ℝ} {g : Sep.Config} (hg : g.X = sc '' X) (gu : g.u = u)
    (h : Sep.Near g) : ∃ a b c, Boxed X u a b c := by
  obtain ⟨z,c',a',b',fit,ex,hz⟩ := h
  obtain ⟨a,ha,rfl⟩ := (show a' ∈ sc '' X from hg ▸ fit.fX)
  obtain ⟨b,hb,rfl⟩ := (show b' ∈ sc '' X from hg ▸ fit.bX)
  obtain ⟨c,hc,rfl⟩ := (show c' ∈ sc '' X from hg ▸ fit.cX)
  have o : (0,0) ∈ X := by
    have hh := fit.oX;rw [hg,← sc0] at hh
    obtain ⟨p,hp,hp1⟩ := hh
    exact sc_inj hp1 ▸ hp
  have e : (1,0) ∈ X := by
    have hh := fit.eX;rw [hg,← sc1] at hh
    obtain ⟨p,hp,hp1⟩ := hh
    exact sc_inj hp1 ▸ hp
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at hz
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := hz
  have low := (Int.cast_le (R:=ℝ) |>.mpr h1).trans fit.lo
  have high := fit.hi.trans (Int.cast_le (R:=ℝ) |>.mpr h2)
  rw [gu] at low high
  have C := Sep.sub_ok fit.cm h3
  have F := Sep.sub_ok fit.fm h4
  have B := Sep.sub_ok fit.bm h5
  norm_num [R.mem,sc,S] at C F B low high
  refine ⟨a,b,c,o,e,ha,hb,hc,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,h⟩ := ex (sc p) (by rw [hg];exact ⟨p,hp,rfl⟩)
    interval_cases i
    · exact .inl (sc_inj (h.trans sc0.symm))
    · exact .inr (.inl (sc_inj (h.trans sc1.symm)))
    · exact .inr (.inr (.inr (.inr (sc_inj h))))
    · exact .inr (.inr (.inl (sc_inj h)))
    · exact .inr (.inr (.inr (.inl (sc_inj h))))
  all_goals try rw [abs_le];constructor
  all_goals linarith only [C,F,B,low,high,kl,ku]

lemma boxed {X : Set P} {u : ℝ} (hu : 0 < u) (hd : Diameter X u) (hs : Gap60 X u) (hx : ∀ p ∈ X, Exposed X p)
    (ht : Triangles X u) (hw : W X u phi) (ho : (0,0) ∈ X) (he : (1,0) ∈ X)
    {c f : P} (hc : c ∈ X) (hf : f ∈ X)
    (ext : ∀ p ∈ X, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ f.2 ≤ p.2 ∧ p.2 ≤ c.2)
    (a : -f.2 ≤ c.2) (x : c.1 ≤ 1/2) (y : c.2 ≤ 1) : ∃ a b c, Boxed X u a b c := by
  obtain ⟨p,hp,q,hq,w⟩ := hw 1 0 (by simpa using hu)
  simp [dot] at w
  have hl : phi * Real.sqrt u ≤ 1 := by linarith [(ext p hp).2.1,(ext q hq).1]
  have hu' : u ≤ 39/100 := by
    have hl' := pow_le_pow_left₀ (mul_nonneg phip.le (Real.sqrt_nonneg _)) hl 2
    rw [mul_pow,Real.sq_sqrt hu.le,phisq] at hl'
    nlinarith [mul_le_mul_of_nonneg_right kl hu.le]
  let g := Sep.config hu hd hs hx ht hw
  apply Sep.near_box (g:=g) rfl rfl
  apply Sep.global g hu' (sc c) (sc f) ⟨_,ho,sc0⟩ ⟨_,he,sc1⟩ ⟨_,hc,rfl⟩ ⟨_,hf,rfl⟩
  · rintro _ ⟨r,hr,rfl⟩
    obtain ⟨h1,h2,h3,h4⟩ := ext r hr
    simp [sc]
    norm_num [S];constructor <;> [linarith;exact ⟨by linarith,by linarith,by linarith⟩]
  all_goals norm_num [sc,S];linarith

theorem classify {X : Set P} (fin : X.Finite) {r : ℝ} (hr : 0 < r)
    (hs : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → (3/5*(2*r))^2 ≤ d 1 p q)
    (hx : ∀ p ∈ X, Exposed X p)
    (ht : Three X r) (hw : W X 1 (phi*(2*r))) : Regular X (2*r) := by
  have ex : ∃ p ∈ X, ∃ q ∈ X, p ≠ q := by
    obtain ⟨p,hp,q,hq,h⟩ := hw 0 1 (by norm_num)
    exact ⟨p,hp,q,hq,fun e => by rw [e,sub_self] at h;norm_num at h;exact (mul_pos phip (by positivity : 0 < 2*r)).not_ge h⟩
  obtain ⟨u,f,hf,h⟩ := get_frame fin (show 0 < 2*r by positivity) ex
  obtain ⟨g,hg,⟨ho,he,hd⟩,c,hc,cx,hy⟩ := orient fin hf h
  have gap : Gap60 (g '' X) u := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne
    rw [hg.lengths]
    have m := mul_le_mul_of_nonneg_left (hs p hp q hq (ne ∘ congrArg g)) hg.scale.le
    have z := div_mul_cancel₀ u (sq_pos_of_pos hg.width).ne'
    linarith only [m,z]
  have exposed : ∀ p ∈ g '' X, Exposed (g '' X) p := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨x,y,ex'⟩ := hx p hp
    let a := g (x,y)
    let b := g (0,0)
    refine ⟨a.1-b.1,u*(a.2-b.2),?_⟩
    rintro _ ⟨q,hq,rfl⟩ ne
    have t := mul_lt_mul_of_pos_left (ex' q hq (ne ∘ congrArg g)) hg.scale
    have t1 := hg.lengths p (x,y)
    have t2 := hg.lengths q (x,y)
    have t3 := hg.lengths p (0,0)
    have t4 := hg.lengths q (0,0)
    simp only [a,b,d,dot] at *
    linarith only [t,t1,t2,t3,t4]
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
  obtain ⟨a',b',c',box⟩ := Sep.boxed hg.pos hd gap exposed tr wide ho he hc ha ext
    ((neg_le_abs _).trans (hy a ha)) cx cy
  obtain ⟨rfl',shape⟩ := unique hg.pos hd tr wide box
  subst u
  exact ⟨g,hg,Set.ext shape⟩

