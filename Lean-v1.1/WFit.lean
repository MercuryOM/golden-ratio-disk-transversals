import Geometry
import WGrid
noncomputable section
namespace Golden.Sep
open Cert
def Exposed (X : Set P) (p : P) :=
  ∃ x y : ℝ, ∀ q ∈ X, q ≠ p → dot x y q < dot x y p
structure Config where
  X : Set P
  u : ℝ
  exposed : ∀ p ∈ X, Exposed X p
  pos : 0 < u
  diam : ∀ p ∈ X, ∀ q ∈ X, d u p q ≤ (S:ℝ)^2
  sep : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 9*u*(S:ℝ)^2 ≤ 25*d u p q
  triples : ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, triOK u S p q r
  wide : ∀ x y : ℝ, 0 < u*x^2+y^2 →
    ∃ p ∈ X, ∃ q ∈ X, M*Real.sqrt (u*x^2+y^2) < dot x y p - dot x y q

structure Fits (g : Config) (z : Box) (c f b : P) : Prop where

  lo : z.u ≤ S*g.u
  hi : S*g.u ≤ z.v
  cm : z.c.mem c
  fm : z.f.mem f
  bm : z.b.mem b
  oX : (0,0) ∈ g.X
  eX : ((S:ℝ),0) ∈ g.X
  cX : c ∈ g.X
  fX : f ∈ g.X
  bX : b ∈ g.X
  ext : ∀ p ∈ g.X, 0 ≤ p.1 ∧ p.1 ≤ S ∧ f.2 ≤ p.2 ∧ p.2 ≤ c.2
  absmax : -f.2 ≤ c.2
  vert : M ≤ c.2 - f.2
  unique : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j → (z.five = true ∨ (i < 4 ∧ j < 4)) →
    (if i = 0 then (0,0) else if i = 1 then ((S:ℝ),0) else if i = 2 then c else if i = 3 then f else b) ≠
    (if j = 0 then (0,0) else if j = 1 then ((S:ℝ),0) else if j = 2 then c else if j = 3 then f else b)

def pt (c f b : P) (i : ℕ) : P := if i = 0 then (0,0) else if i = 1 then ((S:ℝ),0) else
  if i = 2 then c else if i = 3 then f else b
def Rest (c f b p : P) := ∀ i, p ≠ pt c f b i
variable {g : Config} {z : Box} {c f b : P}
theorem Fits.pt_mem (h : Fits g z c f b) (i : ℕ) :
    (z.atP i).mem (pt c f b i) ∧ pt c f b i ∈ g.X := by
  match i with
  | 0 => exact ⟨by simp [Box.atP,pt,R.mem,O],h.oX⟩
  | 1 => exact ⟨by simp [Box.atP,pt,R.mem,E],h.eX⟩
  | 2 => exact ⟨h.cm,h.cX⟩
  | 3 => exact ⟨h.fm,h.fX⟩
  | i+4 => exact ⟨h.bm,h.bX⟩

lemma gap_bounds {a b c d : ℤ} {x y : ℝ} (h : a ≤ x) (j : x ≤ b) (k : c ≤ y) (l : y ≤ d) :
    (gap a b c d : ℝ)^2 ≤ (x-y)^2 ∧ (x-y)^2 ≤ (span a b c d : ℝ)^2 := by
  have e := le_abs_self (x-y)
  have f := neg_le_abs (x-y)
  have t : (gap a b c d : ℝ) ≤ |x-y| := by
    simp only [gap, Int.cast_max, Int.cast_zero, Int.cast_sub,max_le_iff]
    exact ⟨abs_nonneg _,by constructor <;> linarith⟩
  have w : |x-y| ≤ (span a b c d : ℝ) := by
    simp only [span,Int.cast_max,Int.cast_sub]
    have a1 := le_max_left ((d:ℝ)-a) ((b:ℝ)-c)
    have a2 := le_max_right ((d:ℝ)-a) ((b:ℝ)-c)
    rw [abs_le];constructor <;> linarith
  have s : (0:ℝ) ≤ gap a b c d := by exact_mod_cast (le_max_left _ _ : (0:ℤ) ≤ gap a b c d)
  exact ⟨by nlinarith [sq_abs (x-y)],by nlinarith [sq_abs (x-y),abs_nonneg (x-y)]⟩
lemma dist_ok {A B : R} {p q : P} {u : ℤ} (hp : A.mem p) (hq : B.mem q)
    (a : p ∈ g.X) (b' : q ∈ g.X) (hu : u ≤ S*g.u) :
    far u A B ≠ true ∧ ((0:ℝ) ≤ u → p ≠ q → closeW u A B ≠ true) := by
  obtain ⟨l,m⟩ := gap_bounds hp.1 hp.2.1 hq.1 hq.2.1
  obtain ⟨j,k⟩ := gap_bounds hp.2.2.1 hp.2.2.2 hq.2.2.1 hq.2.2.2
  have hd := g.diam p a q b'
  have h0 := g.pos
  constructor
  · intro e
    have y := Int.cast_lt (R := ℝ) |>.mpr (of_decide_eq_true e)
    rw [cast_ds,Int.cast_mul,Int.cast_mul] at y
    unfold d at hd
    nlinarith only [y,mul_le_mul_of_nonneg_left hd spos.le,
      mul_le_mul_of_nonneg_left l spos.le,mul_le_mul_of_nonneg_left j (mul_pos spos h0).le,
      mul_le_mul_of_nonneg_right hu (sq_nonneg (gap A.b A.t B.b B.t : ℝ))]
  · intro hu0 ne e
    have y := Int.cast_lt (R := ℝ) |>.mpr (of_decide_eq_true e)
    rw [Int.cast_mul,cast_ds,Int.cast_mul,Int.cast_mul,Int.cast_mul] at y
    norm_num only [Int.cast_ofNat] at y
    have h := g.sep p a q b' ne
    unfold d at h



    have aux : 0 < 9*(S:ℝ)^2 - 25*(span A.b A.t B.b B.t : ℝ)^2 := by
      by_contra! bad
      nlinarith only [y,mul_le_mul_of_nonneg_left bad hu0,
        mul_nonneg spos.le (sq_nonneg (span A.l A.r B.l B.r : ℝ))]
    nlinarith only [y,mul_le_mul_of_nonneg_left h spos.le,
      mul_le_mul_of_nonneg_left m spos.le,mul_le_mul_of_nonneg_left k (mul_pos spos h0).le,
      mul_le_mul_of_nonneg_right hu aux.le]

lemma reject_ok (h : Fits g z c f b) {q : R} {r : P} (e : q.mem r) (a : r ∈ g.X)
    {i j : ℕ} (ne : i = 5 → r ≠ pt c f b j) (k : rejectW z q i j = true) : False := by
  obtain ⟨i1,i2⟩ := h.pt_mem i
  obtain ⟨j1,j2⟩ := h.pt_mem j
  unfold rejectW at k
  split at k
  · rename_i hi
    simp only [Bool.and_eq_true,decide_eq_true_eq] at k
    exact (dist_ok j1 e j2 a h.lo).2 (by exact_mod_cast k.1) (Ne.symm (ne (beq_iff_eq.mp hi))) k.2
  split at k
  · exact (dist_ok j1 e j2 a h.lo).1 k
  exact no_tri g.pos h.hi k i1 j1 e (g.triples _ i2 _ j2 r a)

lemma high_ok {p : P} {A : R} (h : A.mem p) (x y : ℤ) :
    dot x y p ≤ A.high x y := by
  unfold R.high dot
  push_cast
  apply add_le_add
  · split
    · rename_i h1;exact mul_le_mul_of_nonpos_left h.1 (by exact_mod_cast h1.le)
    · rename_i h1;exact mul_le_mul_of_nonneg_left h.2.1 (by exact_mod_cast (le_of_not_gt h1))
  · split
    · rename_i h1;exact mul_le_mul_of_nonpos_left h.2.2.1 (by exact_mod_cast h1.le)
    · rename_i h1;exact mul_le_mul_of_nonneg_left h.2.2.2 (by exact_mod_cast (le_of_not_gt h1))
lemma bad_ok (h : Fits g z c f b) {n : Band} (lead : n.a < dot n.x n.y b) {k i j : ℕ} (hd : badW z n k i j = true) : False := by
  unfold badW at hd
  split at hd
  · exact lead.not_ge ((high_ok h.bm _ _).trans (by exact_mod_cast (of_decide_eq_true hd : z.b.high n.x n.y ≤ n.a)))
  split at hd
  · simp only [Bool.or_eq_true,decide_eq_true_eq] at hd
    have hc := h.cm.2.2.2
    have hf := h.fm.2.2
    have hb := h.bm.2.2
    have he := (h.ext b h.bX).2.2
    rcases hd with ((e|e)|e)|e <;> have v := Int.cast_lt (R:=ℝ) |>.mpr e <;>
      push_cast at v <;> linarith [h.vert,h.absmax]
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at hd
  apply reject_ok h (h.pt_mem k).1 (h.pt_mem k).2 _ hd.2
  intro e
  obtain ⟨⟨⟨u,v⟩,w⟩,t⟩ := hd.1.resolve_left (not_not.mpr e)
  exact h.unique k j u v w t

lemma sub_ok {p : P} {A B : R} (h : A.mem p) (e : A.sub B = true) : B.mem p := by
  simp only [R.sub,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨u,v⟩,w⟩,t⟩ := e
  exact ⟨le_trans (by exact_mod_cast u) h.1,h.2.1.trans (by exact_mod_cast v),
    le_trans (by exact_mod_cast w) h.2.2.1,h.2.2.2.trans (by exact_mod_cast t)⟩
lemma cut_ok {p : P} {A : R} (h : A.mem p) (y : Bool) (m : ℤ) :
    (A.cut y m false).mem p ∨ (A.cut y m true).mem p := by
  cases y
  · exact (le_total p.1 m).imp (fun a => ⟨h.1,a,h.2.2⟩) (fun a => ⟨a,h.2⟩)
  · exact (le_total p.2 m).imp (fun a => ⟨h.1,h.2.1,h.2.2.1,a⟩) (fun a => ⟨h.1,h.2.1,a,h.2.2.2⟩)
lemma Fits.world (h : Fits g z c f b) {p : P} (hp : p ∈ g.X) : z.world.mem p := by
  obtain ⟨a,d',l,r⟩ := h.ext p hp
  exact ⟨by simpa [Box.world] using a,d',h.fm.2.2.1.trans l,r.trans h.cm.2.2.2⟩
lemma Fits.split (h : Fits g z c f b) (i : ℕ) (y : Bool) (m : ℤ) :
    Fits g (z.cut i y m false) c f b ∨ Fits g (z.cut i y m true) c f b := by
  match i with
  | 0 => exact (le_total ((S:ℝ)*g.u) m).imp (fun t => {h with hi:=t}) (fun t => {h with lo:=t})
  | 1 => exact (cut_ok h.cm y m).imp (fun t => {h with cm:=t}) (fun t => {h with cm:=t})
  | 2 => exact (cut_ok h.fm y m).imp (fun t => {h with fm:=t}) (fun t => {h with fm:=t})
  | _+3 => exact (cut_ok h.bm y m).imp (fun t => {h with bm:=t}) (fun t => {h with bm:=t})

