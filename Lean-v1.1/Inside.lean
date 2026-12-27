import WFit
noncomputable section
namespace Golden.Sep
open Cert

lemma left_ok {A B C : R} {p q r : P} (e : left A B C = true)
    (a : A.mem p) (b : B.mem q) (c : C.mem r) : 0 ≤ area p q r := by
  obtain ⟨x,y,hx,h1⟩ := choose2 a (fun m => area m q r) (by intro; simp [area];ring)
  obtain ⟨u,v,hu,h2⟩ := choose2 b (fun m => area (up x y) m r) (by intro;simp [area];ring)
  apply le_trans _ (h2.trans h1)
  have h := all_ok (all_ok e hx) hu
  have h' := Int.cast_le (R:=ℝ) |>.mpr (of_decide_eq_true h)
  have t := high_ok c (v-y) (x-u)
  unfold dot at t
  push_cast at h' t
  simp only [area,up]
  linarith

variable {g : Config} {z : Box} {c f b : P}
lemma cycle_bad (h : Fits g z c f b) {p : P} (hx : p ∈ g.X) (hr : Rest c f b p)
    {i j l : ℕ} (one : i=1 ∨ j=1 ∨ l=1)
    (a1 : 0 ≤ area (0,0) (pt c f b i) p)
    (a2 : 0 ≤ area (pt c f b i) (pt c f b j) p)
    (a3 : 0 ≤ area (pt c f b j) (pt c f b l) p)
    (a4 : 0 ≤ area (pt c f b l) c p)
    (a5 : 0 ≤ area c (0,0) p) : False := by
  obtain ⟨x,y,exp⟩ := g.exposed p hx
  let q := pt c f b
  let d' := fun a => dot x y p - dot x y a
  let n := fun a => dot (-y) x a - dot (-y) x p
  let s := fun i => n (q i) / d' (q i)
  have pos (i) : 0 < d' (q i) := sub_pos.mpr (exp _ (h.pt_mem i).2 (hr i).symm)
  have hn : 0 < x^2+y^2 := by
    have hh := pos 0
    unfold d' dot at hh
    by_contra! e
    have xx : x = 0 := by nlinarith [sq_nonneg y]
    have yy : y = 0 := by nlinarith [sq_nonneg x]
    simp [xx,yy] at hh
  have rel (u v : ℕ) : s v ≤ s u ↔ 0 ≤ area (q u) (q v) p := by
    unfold s
    rw [div_le_div_iff₀ (pos v) (pos u)]
    have e : n (q u) * d' (q v) - n (q v) * d' (q u) = (x^2+y^2)*area (q u) (q v) p := by
      unfold n d' area dot;ring
    rw [← sub_nonneg,e,mul_nonneg_iff_of_pos_left hn]
  have s1 := (rel 0 i).mpr a1
  have s2 := (rel i j).mpr a2
  have s3 := (rel j l).mpr a3
  have s4 := (rel l 2).mpr a4
  have s5 := (rel 2 0).mpr a5
  have s6 : s 0 = s 1 := by rcases one with rfl|rfl|rfl <;> linarith
  have s7 : s 0 = s 2 := by linarith
  have vanish (i j : ℕ) (e : s i = s j) : area (q i) (q j) p = 0 := by
    have a := (rel i j).mp e.ge
    have t := (rel j i).mp e.le
    rw [area_flip] at t;linarith
  have v1 : area (0,0) ((S:ℝ),0) p = 0 := vanish 0 1 s6
  have v2 : area ((S:ℝ),0) c p = 0 := vanish 1 2 (s6.symm.trans s7)
  have v3 : area c (0,0) p = 0 := vanish 2 0 s7.symm
  have cy : 0 < c.2 := by linarith [h.vert,h.absmax,mpos]
  simp only [area] at v1 v2 v3
  linarith only [v1,v2,v3,mul_pos spos cy]
lemma see_ok (h : Fits g z c f b) {p : P} (hx : p ∈ g.X) (hr : Rest c f b p)
    {f' : R → Bool} {t : Scan} {q : R} (e : q.mem p) (a : seeW z f' q t = true) :
    ∃ s : R, s.mem p ∧ f' s = true := by
  induction t generalizing q with
  | no i j => exact (reject_ok h e hx (fun _ => hr j) a).elim
  | yes => exact ⟨q,e,a⟩
  | split y m l r il ir =>
    simp only [seeW,Bool.and_eq_true] at a
    exact (cut_ok e y m).elim (fun e' => il e' a.1) (fun e' => ir e' a.2)
  | inside d =>
    have o : O.mem (0,0) := (h.pt_mem 0).1
    have u : E.mem ((S:ℝ),0) := (h.pt_mem 1).1
    cases d <;> simp only [seeW,Bool.false_eq_true,if_false,if_true,cycle5,Bool.and_eq_true] at a <;>
      obtain ⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩ := a
    · exact (cycle_bad h hx hr (i:=4) (j:=3) (l:=1) (by decide)
        (left_ok e1 o h.bm e) (left_ok e2 h.bm h.fm e) (left_ok e3 h.fm u e)
        (left_ok e4 u h.cm e) (left_ok e5 h.cm o e)).elim
    · exact (cycle_bad h hx hr (i:=3) (j:=1) (l:=4) (by decide)
        (left_ok e1 o h.fm e) (left_ok e2 h.fm u e) (left_ok e3 u h.bm e)
        (left_ok e4 h.bm h.cm e) (left_ok e5 h.cm o e)).elim
