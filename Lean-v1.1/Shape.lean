import Global
import Rigid
noncomputable section
namespace Golden
open Cert
def k : ℝ := (Real.sqrt 5 - 1)/2
def phi : ℝ := 1+k
lemma ksq : k^2+k=1 := by
  unfold k; nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
lemma kl : 61803398/100000000 ≤ k := by
  unfold k;nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg 5]
lemma ku : k ≤ 618034/1000000 := by
  unfold k;nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg 5]
lemma phip : 0 < phi := by unfold phi;linarith [kl]
lemma phisq : phi^2 = 2+k := by unfold phi;linarith [ksq]
lemma phi_def : phi = (1+Real.sqrt 5)/2 := by unfold phi k;ring

def W (X : Set P) (u l : ℝ) := ∀ x y : ℝ, 0 < u*x^2+y^2 →
  ∃ p ∈ X, ∃ q ∈ X, l*Real.sqrt (u*x^2+y^2) ≤ dot x y p - dot x y q
def Triangles (X : Set P) (u : ℝ) := ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, triOK u 1 p q r
def Diameter (X : Set P) (u : ℝ) := ∀ p ∈ X, ∀ q ∈ X, d u p q ≤ 1
def Gap (X : Set P) (u : ℝ) := ∀ p ∈ X, ∀ q ∈ X, p ≠ q → u ≤ d u p q

def sc (p : P) : P := (S*p.1,S*p.2)
lemma d_sc (p q : P) (u : ℝ) : d u (sc p) (sc q) = (S:ℝ)^2*d u p q := by
  simp [d,sc]; ring
lemma a_sc (p q r : P) : area (sc p) (sc q) (sc r) = (S:ℝ)^2*area p q r := by
  simp [area,sc];ring
lemma dot_sc (p : P) (x y : ℝ) : dot x y (sc p) = S*dot x y p := by simp [dot,sc];ring
lemma sc_inj : Function.Injective sc := by
  intro p q h
  simp only [sc,Prod.mk.injEq] at h
  exact Prod.ext (mul_left_cancel₀ spos.ne' h.1) (mul_left_cancel₀ spos.ne' h.2)
lemma sc0 : sc (0,0) = (0,0) := by simp [sc]
lemma sc1 : sc (1,0) = ((S:ℝ),0) := by simp [sc]

def config {X : Set P} {u : ℝ} (hu : 0 < u) (hd : Diameter X u) (hs : Gap X u)
    (ht : Triangles X u) (hw : W X u phi) : Config where
  X := sc '' X
  u := u
  pos := hu
  diam := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    rw [d_sc]; exact mul_le_of_le_one_right (sq_nonneg _) (hd p hp q hq)
  sep := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne
    rw [d_sc,mul_comm u]
    exact mul_le_mul_of_nonneg_left (hs p hp q hq (ne ∘ congrArg sc)) (sq_nonneg _)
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

structure Boxed (X : Set P) (u : ℝ) (a b c : P) : Prop where
  oX : (0,0) ∈ X
  eX : (1,0) ∈ X
  aX : a ∈ X
  bX : b ∈ X
  cX : c ∈ X
  full : ∀ p ∈ X, p=(0,0) ∨ p=(1,0) ∨ p=a ∨ p=b ∨ p=c
  U : |u-(2-k)/4| ≤ 1/8000
  X1 : |c.1-(1-k)/2| ≤ 1/8000
  Y : |c.2-1| ≤ 1/8000
  A : |a.1-1/2| ≤ 1/8000
  H : |a.2+k| ≤ 1/8000
  B : |b.1-(1+k)/2| ≤ 1/8000
  J : |b.2-1| ≤ 1/8000
  ct : c.2 ≤ 1
  bt : b.2 ≤ 1

lemma near_box {X : Set P} {u : ℝ} {g : Config} (hg : g.X = sc '' X) (gu : g.u = u)
    (h : Near g) : ∃ a b c, Boxed X u a b c := by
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
  have C := sub_ok fit.cm h3
  have F := sub_ok fit.fm h4
  have B := sub_ok fit.bm h5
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

lemma boxed {X : Set P} {u : ℝ} (hu : 0 < u) (hd : Diameter X u) (hs : Gap X u)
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
  let g := config hu hd hs ht hw
  apply near_box (g:=g) rfl rfl
  apply Cert.global g hu' (sc c) (sc f) ⟨_,ho,sc0⟩ ⟨_,he,sc1⟩ ⟨_,hc,rfl⟩ ⟨_,hf,rfl⟩
  · rintro _ ⟨r,hr,rfl⟩
    obtain ⟨h1,h2,h3,h4⟩ := ext r hr
    simp [sc]
    norm_num [S];constructor <;> [linarith;exact ⟨by linarith,by linarith,by linarith⟩]
  all_goals norm_num [sc,S];linarith

