import Grid
noncomputable section
namespace Golden
abbrev P := ℝ × ℝ
def area (p q r : P) : ℝ := (q.1-p.1)*(r.2-p.2)-(r.1-p.1)*(q.2-p.2)
def d (u : ℝ) (p q : P) := (p.1-q.1)^2+u*(p.2-q.2)^2
def dot (x y : ℝ) (p : P) := x*p.1+y*p.2
def triOK (u s : ℝ) (p q r : P) :=
  area p q r ^ 2 ≤ s^2 * d u p q ∨ area p q r ^ 2 ≤ s^2 * d u p r ∨
  area p q r ^ 2 ≤ s^2 * d u q r

theorem d_comm (u : ℝ) (p q : P) : d u p q = d u q p := by unfold d; ring
theorem area_cyc (p q r : P) : area p q r = area q r p := by unfold area; ring
theorem area_flip (p q r : P) : area p q r = -area q p r := by unfold area; ring
theorem cauchy (u a b x y : ℝ) (h : 0 ≤ u) :
    (a*x+u*b*y)^2 ≤ (a^2+u*b^2)*(x^2+u*y^2) := by
  nlinarith only [mul_nonneg h (sq_nonneg (a*y-b*x))]
namespace Cert
def R.mem (z : R) (p : P) : Prop :=
  z.l ≤ p.1 ∧ p.1 ≤ z.r ∧ z.b ≤ p.2 ∧ p.2 ≤ z.t
def R.corner (z : R) (a b : ℤ) := (a=z.l ∨ a=z.r) ∧ (b=z.b ∨ b=z.t)
def up (a b : ℤ) : P := (a,b)
lemma spos : (0:ℝ) < S := by norm_num [S]
lemma mpos : (0:ℝ) < M := by norm_num [M]
lemma all_ok {z : R} {f : ℤ → ℤ → Bool} (h : z.all f = true) {a b : ℤ}
    (hc : z.corner a b) : f a b = true := by
  simp only [R.all,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  rcases hc with ⟨rfl|rfl,rfl|rfl⟩ <;> grind

lemma choose1 {a b : ℤ} {x : ℝ} (hl : a ≤ x) (hr : x ≤ b) (v : ℝ) :
    ∃ i : ℤ, (i=a ∨ i=b) ∧ v*i ≤ v*x := by
  rcases le_total 0 v with h|h
  · exact ⟨a,.inl rfl,mul_le_mul_of_nonneg_left hl h⟩
  · exact ⟨b,.inr rfl,mul_le_mul_of_nonpos_left hr h⟩

def Lin (f : P → ℝ) := ∀ p, f p =
  (f (1,0)-f (0,0))*p.1+(f (0,1)-f (0,0))*p.2+f (0,0)
lemma choose2 {z : R} {p : P} (h : z.mem p) (f : P → ℝ) (hl : Lin f) :
    ∃ i j, z.corner i j ∧ f (up i j) ≤ f p := by
  obtain ⟨i,hi,ai⟩ := choose1 h.1 h.2.1 (f (1,0)-f (0,0))
  obtain ⟨j,hj,aj⟩ := choose1 h.2.2.1 h.2.2.2 (f (0,1)-f (0,0))
  exact ⟨i,j,⟨hi,hj⟩,by rw [hl (up i j),hl p];exact add_le_add_left (add_le_add ai aj) _⟩

def Multi (f : P → P → P → ℝ) :=
  (∀ q r, Lin (fun p => f p q r)) ∧ (∀ p r, Lin (fun q => f p q r)) ∧
  (∀ p q, Lin (fun r => f p q r))
lemma extend {A B C : R} {p q r : P} (hp : A.mem p) (hq : B.mem q) (hr : C.mem r)
    (f : P → P → P → ℝ) (hm : Multi f) (t : ℝ)
    (ha : ∀ i j k l m n, A.corner i j → B.corner k l → C.corner m n →
        t < f (up i j) (up k l) (up m n)) : t < f p q r := by
  obtain ⟨i,j,a,x⟩ := choose2 hp _ (hm.1 q r)
  obtain ⟨k,l,b,y⟩ := choose2 hq _ (hm.2.1 (up i j) r)
  obtain ⟨m,n,c,z⟩ := choose2 hr _ (hm.2.2 (up i j) (up k l))
  exact (ha _ _ _ _ _ _ a b c).trans_le (z.trans (y.trans x))
lemma cast_det (i j k l m n : ℤ) :
    (det i j k l m n : ℝ) = area (up i j) (up k l) (up m n) := by
  simp [det,area,up]
lemma cast_ds (u x y : ℤ) :
    (ds u x y : ℝ) = S*(x:ℝ)^2+u*(y:ℝ)^2 := by
  simp [ds,sq,pow_two]
lemma ds_mono {a b y t : ℝ} (h : a ≤ b) (ht : t ≤ 0) :
    t*b*y^2 ≤ t*a*y^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left h ht) (sq_nonneg _)

lemma corner_tri {A B C : R} {v i j k l m n : ℤ} {u : ℝ}
    (hv : S*u ≤ v) (h : tri v A B C = true)
    (a : A.corner i j) (b : B.corner k l) (c : C.corner m n) :
    let p := up i j
    let q := up k l
    let r := up m n
    0 < area p q r ∧ (S:ℝ)^2 * d u p q < area p q r ^ 2 ∧
      (S:ℝ)^2 * d u p r < area p q r ^ 2 ∧ (S:ℝ)^2 * d u q r < area p q r ^ 2 := by
  have g := all_ok (all_ok (all_ok h a) b) c
  simp only [Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨⟨g0,g1⟩,g2⟩,g3⟩ := g
  have aux (x y a' b' : ℤ) (hg : S*ds v (x-a') (y-b') < sq (det i j k l m n)) :
      (S:ℝ)^2*d u (up x y) (up a' b') < area (up i j) (up k l) (up m n)^2 := by
    have hh := Int.cast_lt (R := ℝ) |>.mpr hg
    rw [Int.cast_mul,cast_ds,Int.cast_sub,Int.cast_sub,sq,Int.cast_mul,cast_det] at hh
    unfold d up at ⊢; unfold up at hh
    dsimp
    nlinarith only [hh,mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hv (sq_nonneg ((y:ℝ)-b'))) spos.le]
  exact ⟨by rw [← cast_det]; exact_mod_cast g0,aux _ _ _ _ g1,aux _ _ _ _ g2,aux _ _ _ _ g3⟩


theorem tangent (u : ℝ) (hu : 0 < u) (p q : P) :
    ∃ x y : ℝ, x^2+u*y^2 ≤ (S:ℝ)^2 ∧
      (S:ℝ)^2*d u p q = (x*(p.1-q.1)+u*y*(p.2-q.2))^2 ∧
      0 ≤ x*(p.1-q.1)+u*y*(p.2-q.2) := by
  have hd : 0 ≤ d u p q := by unfold d; positivity
  rcases hd.eq_or_lt with h|h
  · exact ⟨0,0,by simp [sq_nonneg],by simp [← h],by simp⟩
  let v := (S:ℝ)/Real.sqrt (d u p q)
  have h1 : v^2*d u p q = (S:ℝ)^2 := by
    unfold v; rw [div_pow,Real.sq_sqrt hd,div_mul_cancel₀ _ h.ne']
  refine ⟨v*(p.1-q.1),v*(p.2-q.2),?_,?_,?_⟩
  · rw [← h1]; unfold d; exact le_of_eq (by ring)
  · rw [← h1]; unfold d; ring
  · have hv : 0 ≤ v := div_nonneg spos.le (Real.sqrt_nonneg _)
    convert mul_nonneg hv hd using 1
    unfold d; ring

lemma strict_dot {u x y a b h : ℝ} (hu : 0 ≤ u) (hs : x^2+u*y^2 ≤ (S:ℝ)^2)
    (hh : 0 < h) (hg : (S:ℝ)^2*(a^2+u*b^2) < h^2) : 0 < h-(x*a+u*y*b) := by
  have t := (cauchy u x y a b hu).trans (mul_le_mul_of_nonneg_right hs
    (show 0 ≤ a^2+u*b^2 by positivity))
  nlinarith only [t,hg,hh]

set_option maxHeartbeats 1000000 in
lemma no_tri {A B C : R} {p q r : P} {v : ℤ} {u : ℝ}
    (hu : 0 < u) (hv : S*u ≤ v) (h : tri v A B C = true)
    (a : A.mem p) (b : B.mem q) (c : C.mem r) (ht : triOK u S p q r) : False := by
  have aux (f : P → P → P → P × P)
      (hl : ∀ x y : ℝ, Multi (fun i j k => area i j k -
        (x*((f i j k).1.1-(f i j k).2.1)+u*y*((f i j k).1.2-(f i j k).2.2))))
      (hb : ∀ i j k l m n, A.corner i j → B.corner k l → C.corner m n →
        let z := f (up i j) (up k l) (up m n)
        (S:ℝ)^2*d u z.1 z.2 < area (up i j) (up k l) (up m n)^2)
      (he : area p q r ^ 2 ≤ (S:ℝ)^2*d u (f p q r).1 (f p q r).2) : False := by
    obtain ⟨x,y,hs,heq,hpos⟩ := tangent u hu (f p q r).1 (f p q r).2
    have hh := extend a b c _ (hl x y) 0 (fun i j k l m n g1 g2 g3 =>
      strict_dot hu.le hs (corner_tri hv h g1 g2 g3).1 (hb i j k l m n g1 g2 g3))
    nlinarith only [hh,heq,he,hpos]
  rcases ht with e|e|e
  · refine aux (fun i j _ => (i,j)) ?_ (fun _ _ _ _ _ _ i j k => (corner_tri hv h i j k).2.1) e
    refine fun x y => ⟨?_,?_,?_⟩ <;> intros <;> simp [Lin,area] <;> intros <;> ring
  · refine aux (fun i _ k => (i,k)) ?_ (fun _ _ _ _ _ _ i j k => (corner_tri hv h i j k).2.2.1) e
    refine fun x y => ⟨?_,?_,?_⟩ <;> intros <;> simp [Lin,area] <;> intros <;> ring
  · refine aux (fun _ j k => (j,k)) ?_ (fun _ _ _ _ _ _ i j k => (corner_tri hv h i j k).2.2.2) e
    refine fun x y => ⟨?_,?_,?_⟩ <;> intros <;> simp [Lin,area] <;> intros <;> ring
