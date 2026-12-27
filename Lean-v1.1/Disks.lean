import Unique
noncomputable section
namespace Golden

def disk (p : P) (r : ℝ) : Set P := {q | d 1 p q ≤ r^2}
def line (x y t : ℝ) : Set P := {p | dot x y p = t}
def Trans (X : Set P) (r : ℝ) := ∃ x y t : ℝ, 0 < x^2+y^2 ∧
  ∀ p ∈ X, ∃ q ∈ disk p r, q ∈ line x y t
def Three (X : Set P) (r : ℝ) := ∀ p ∈ X, ∀ q ∈ X, ∀ s ∈ X,
  p ≠ q → p ≠ s → q ≠ s → Trans {p,q,s} r
def Apart (X : Set P) (r : ℝ) := ∀ p ∈ X, ∀ q ∈ X, p ≠ q → Disjoint (disk p r) (disk q r)
def Strip (X : Set P) (w : ℝ) := ∃ x y : ℝ, 0 < x^2+y^2 ∧
  ∀ p ∈ X, ∀ q ∈ X, dot x y p - dot x y q ≤ w * Real.sqrt (x^2+y^2)

lemma dd (p q : P) : 0 ≤ d 1 p q := by unfold d; positivity
lemma dpos {p q : P} (hne : p ≠ q) : 0 < d 1 p q := by
  by_contra! h
  unfold d at h
  apply hne
  exact Prod.ext (by nlinarith [sq_nonneg (p.2-q.2)]) (by nlinarith [sq_nonneg (p.1-q.1)])

lemma proj (p q : P) (x y : ℝ) :
    (dot x y p - dot x y q)^2 ≤ (x^2+y^2)*d 1 p q := by
  unfold dot d
  nlinarith only [sq_nonneg (x*(p.2-q.2)-y*(p.1-q.1))]

lemma line_hit (p : P) {r x y : ℝ} (hr : 0 ≤ r) (hn : 0 < x^2+y^2) (t : ℝ) :
    (∃ q ∈ disk p r, q ∈ line x y t) ↔ |dot x y p-t| ≤ r*Real.sqrt (x^2+y^2) := by
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg hr (Real.sqrt_nonneg _)),sq_abs,mul_pow,Real.sq_sqrt hn.le]
  constructor
  · rintro ⟨q,hq,h⟩
    change dot x y q = t at h
    rw [← h,mul_comm (r^2)]
    exact (proj p q x y).trans (mul_le_mul_of_nonneg_left hq hn.le)
  · intro h
    let v := (dot x y p - t)/(x^2+y^2)
    have e : v*(x^2+y^2) = dot x y p-t := div_mul_cancel₀ _ hn.ne'
    refine ⟨(p.1-v*x,p.2-v*y),?_,?_⟩
    · change d 1 p _ ≤ r^2
      simp only [d]
      rw [← e] at h
      apply le_of_mul_le_mul_right _ hn
      linarith only [h]
    · change dot x y _ = t
      unfold dot at *
      dsimp;linarith

lemma maximum {α : Type} {X : Set α} (fin : X.Finite) (ne : X.Nonempty) (f : α → ℝ) :
    ∃ p ∈ X, ∀ q ∈ X, f q ≤ f p := by
  classical
  obtain ⟨p,hp,h⟩ := Finset.exists_max_image fin.toFinset f (by
    obtain ⟨q,hq⟩ := ne; exact ⟨q,by simpa using hq⟩)
  exact ⟨p,by simpa using hp,fun q hq => h q (by simpa using hq)⟩

lemma trans_strip {X : Set P} (fin : X.Finite) {r : ℝ} (hr : 0 ≤ r) :
    Trans X r ↔ Strip X (2*r) := by
  constructor
  · rintro ⟨x,y,t,hn,h⟩
    refine ⟨x,y,hn,fun p hp q hq => ?_⟩
    linarith [abs_le.mp ((line_hit p hr hn t).mp (h p hp)),
      abs_le.mp ((line_hit q hr hn t).mp (h q hq))]
  · rintro ⟨x,y,hn,h⟩
    rcases X.eq_empty_or_nonempty with hx|hx
    · subst X; exact ⟨x,y,0,hn,by simp⟩
    obtain ⟨p,hp,a⟩ := maximum fin hx (dot x y)
    refine ⟨x,y,dot x y p-r*Real.sqrt (x^2+y^2),hn,fun q hq => ?_⟩
    rw [line_hit q hr hn,abs_le]
    constructor <;> linarith [h p hp q hq,a q hq]

lemma apart_iff {X : Set P} {r : ℝ} : Apart X r ↔
    ∀ p ∈ X, ∀ q ∈ X, p ≠ q → (2*r)^2 < d 1 p q := by
  constructor
  · intro h p hp q hq ne
    by_contra! t
    let m : P := ((p.1+q.1)/2,(p.2+q.2)/2)
    have z := Set.disjoint_left.mp (h p hp q hq ne)
    refine z (show m ∈ disk p r from ?_) (show m ∈ disk q r from ?_)
    all_goals simp only [disk,Set.mem_ofPred_eq,d,m] at *;linarith only [t]
  · intro h p hp q hq ne
    rw [Set.disjoint_left]
    intro a ha hb
    have v := h p hp q hq ne
    simp only [disk,Set.mem_ofPred_eq,d] at ha hb v
    nlinarith only [ha,hb,v,sq_nonneg (p.1+q.1-2*a.1),sq_nonneg (p.2+q.2-2*a.2)]

lemma if_no_strip {X : Set P} {w : ℝ} (h : ¬Strip X w) : W X 1 w := by
  unfold Strip at h
  push Not at h
  intro x y hn
  simp only [one_mul] at *
  obtain ⟨p,hp,q,hq,t⟩ := h x y hn
  exact ⟨p,hp,q,hq,t.le⟩

lemma cyc {p q r : P} {u w : ℝ} (h : triOK u w p q r) : triOK u w r p q := by
  unfold triOK at *
  rw [area_cyc r,d_comm u r p,d_comm u r q];tauto
lemma flip {p q r : P} {u w : ℝ} (h : triOK u w p q r) : triOK u w q p r := by
  unfold triOK at *
  rw [area_flip q,neg_sq,d_comm u q];tauto

lemma middle {p q r : P} {x y w : ℝ} (hw : 0 ≤ w) (hn : 0 < x^2+y^2)
    (h1 : dot x y p ≤ dot x y q) (h2 : dot x y q ≤ dot x y r)
    (h3 : dot x y r - dot x y p ≤ w*Real.sqrt (x^2+y^2)) :
    triOK 1 w p q r := by
  let N := x^2+y^2
  let L := max (d 1 p q) (d 1 q r)
  let z := Real.sqrt (N*L)
  have hL := le_max_left (d 1 p q) (d 1 q r)
  have hR := le_max_right (d 1 p q) (d 1 q r)
  have hl : 0 ≤ L := (dd p q).trans hL
  have hz : z^2=N*L := Real.sq_sqrt (mul_nonneg hn.le hl)
  have zn : 0 ≤ z := Real.sqrt_nonneg _
  let s := dot (-y) x
  have aux (i j : P) (h : d 1 i j ≤ L) : -z ≤ s i - s j ∧ s i - s j ≤ z := by
    rw [← abs_le,← sq_le_sq₀ (abs_nonneg _) zn,sq_abs,hz]
    have u := proj i j (-y) x
    rw [neg_sq,add_comm (y^2)] at u
    exact u.trans (mul_le_mul_of_nonneg_left h hn.le)
  have a := aux p q hL
  have b := aux q r hR
  have h : |N*area p q r| ≤ w*Real.sqrt N*z := by
    have hd : N*area p q r =
        (dot x y q-dot x y p)*(s r-s q) - (dot x y r-dot x y q)*(s q-s p) := by
      simp [N,area,s,dot];ring
    rw [hd,abs_le]
    change dot x y r - dot x y p ≤ w*Real.sqrt N at h3
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_right h3 zn,
      mul_le_mul_of_nonneg_left b.1 (sub_nonneg.mpr h1),mul_le_mul_of_nonneg_left b.2 (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left a.1 (sub_nonneg.mpr h2),mul_le_mul_of_nonneg_left a.2 (sub_nonneg.mpr h2)]
  have g := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,mul_pow,mul_pow,hz,Real.sq_sqrt hn.le] at g
  have e : area p q r ^2 ≤ w^2*L := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0<N from hn));linarith only [g]
  unfold L at e
  rcases le_total (d 1 p q) (d 1 q r) with l|l
  · rw [max_eq_right l] at e; exact .inr (.inr e)
  · rw [max_eq_left l] at e; exact .inl e

lemma three_area {X : Set P} {r : ℝ} (hr : 0 ≤ r) (h : Three X r) :
    ∀ p ∈ X, ∀ q ∈ X, ∀ s ∈ X, triOK 1 (2*r) p q s := by
  intro p hp q hq s hs
  by_cases a : p=q
  · subst q;left;simp [area,d]
  by_cases b : p=s
  · subst s;right;left;simp [area,d]
  by_cases c : q=s
  · subst s;right;right;simp [area,d]
  obtain ⟨x,y,hn,g⟩ := (trans_strip (by simp) hr).mp (h p hp q hq s hs a b c)
  have hw : 0 ≤ 2*r := by positivity
  rcases le_total (dot x y p) (dot x y q) with h1|h1 <;>
    rcases le_total (dot x y p) (dot x y s) with h2|h2 <;>
    rcases le_total (dot x y q) (dot x y s) with h3|h3
  · exact middle hw hn h1 h3 (g s (by simp) p (by simp))
  · exact flip (cyc (middle hw hn h2 h3 (g q (by simp) p (by simp))))
  · exact cyc (cyc (middle hw hn h2 h1 (g q (by simp) s (by simp))))
  · exact cyc (cyc (middle hw hn h2 h1 (g q (by simp) s (by simp))))
  · exact flip (middle hw hn h1 h2 (g s (by simp) q (by simp)))
  · exact flip (middle hw hn h1 h2 (g s (by simp) q (by simp)))
  · exact cyc (middle hw hn h3 h2 (g p (by simp) q (by simp)))
  · exact cyc (flip (middle hw hn h3 h1 (g p (by simp) s (by simp))))

