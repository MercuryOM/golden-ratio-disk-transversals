import WBand
noncomputable section
namespace Golden.Sep
open Cert
def axis (u v w : ℤ) (p q : P) : ℝ :=
  ((S:ℝ)*v*(q.1-p.1)+u*w*(q.2-p.2))*M

set_option maxHeartbeats 1000000 in
lemma edge_ok {A B C : R} {i j k l : ℤ} {p q r : P} (hl : 0 < l)
    (e : edge i j k l A B C = true) (a : A.mem p) (b : B.mem q) (c : C.mem r) :
    0 ≤ area p q r ∧ area p q r * l * S < axis i j k p q := by
  have aux (x y u v : ℤ) (hx : A.corner x y) (hu : B.corner u v) :
      0 ≤ area (up x y) (up u v) r ∧ area (up x y) (up u v) r * l * S < axis i j k (up x y) (up u v) := by
    have h := all_ok (all_ok e hx) hu
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have h1 := Int.cast_le (R:=ℝ) |>.mpr h.1
    have h2 := Int.cast_lt (R:=ℝ) |>.mpr h.2
    have t1 := high_ok c (v-y) (x-u)
    have t2 := high_ok c (y-v) (u-x)
    unfold dot at t1 t2
    push_cast at h1 h2 t1 t2
    have hp : (0:ℝ) < l := by exact_mod_cast hl
    unfold axis area up
    dsimp
    exact ⟨by linarith only [h1,t1],by
      linarith only [h2,mul_le_mul_of_nonneg_right t2 (mul_pos hp spos).le]⟩
  constructor
  · obtain ⟨x,y,hx,h1⟩ := choose2 a (fun m => area m q r) (by intro; simp [area];ring)
    obtain ⟨u,v,hu,h2⟩ := choose2 b (fun m => area (up x y) m r) (by intro;simp [area];ring)
    exact (aux x y u v hx hu).1.trans (h2.trans h1)
  · let F := fun a' b' => axis i j k a' b' - area a' b' r * l * S
    obtain ⟨x,y,hx,h1⟩ := choose2 a (fun m => F m q) (by intro;simp [F,area,axis];ring)
    obtain ⟨u,v,hu,h2⟩ := choose2 b (fun m => F (up x y) m) (by intro;simp [F,area,axis];ring)
    exact sub_pos.mp ((sub_pos.mpr (aux x y u v hx hu).2).trans_le (h2.trans h1))

lemma axis_bound {u : ℝ} {i j k l : ℤ} {p q : P} (hu : 0 ≤ (i:ℝ)) (hv : i ≤ S*u)
    (hd : ds i j k ≤ S*Cert.sq l) (hl : 0 < l) (ha : 0 < axis i j k p q) :
    0 < d u p q ∧ axis i j k p q ≤ M * Real.sqrt (d u p q) * l * S := by
  have h := Int.cast_le (R:=ℝ) |>.mpr hd
  rw [cast_ds,Int.cast_mul,Cert.sq,Int.cast_mul] at h
  have hu' : 0 ≤ u := nonneg_of_mul_nonneg_right (hu.trans hv) spos
  have ht : (0:ℝ) < l := by exact_mod_cast hl
  have hq : (S:ℝ)*j*(q.1-p.1)+i*k*(q.2-p.2) > 0 :=
    pos_of_mul_pos_left ha mpos.le
  have t := mul_nonneg hu (mul_nonneg spos.le
    (sq_nonneg ((j:ℝ)*(q.2-p.2)-k*(q.1-p.1))))
  have s : 0 ≤ (S:ℝ)*(q.1-p.1)^2+i*(q.2-p.2)^2 :=
    add_nonneg (mul_nonneg spos.le (sq_nonneg _)) (mul_nonneg hu (sq_nonneg _))
  have a : ((S:ℝ)*j*(q.1-p.1)+i*k*(q.2-p.2))^2 ≤ ((l:ℝ)*S)^2*d u p q := by
    unfold d
    nlinarith only [t,mul_le_mul_of_nonneg_right h s,
      mul_le_mul_of_nonneg_right hv (mul_nonneg (mul_nonneg spos.le (sq_nonneg (l:ℝ))) (sq_nonneg (q.2-p.2)))]
  have b := pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos hq) a) (sq_nonneg _)
  refine ⟨b,?_⟩
  have g : (S:ℝ)*j*(q.1-p.1)+i*k*(q.2-p.2) ≤ (l:ℝ)*S*Real.sqrt (d u p q) := by
    apply le_of_sq_le_sq _ (mul_nonneg (mul_pos ht spos).le (Real.sqrt_nonneg _))
    rw [mul_pow,Real.sq_sqrt b.le];exact a
  unfold axis; linarith only [mul_le_mul_of_nonneg_right g mpos.le]
variable {g : Config} {z : Box} {c f b : P}
lemma thin_ok (h : Fits g z c f b) {i j : ℕ} {v w l : ℤ}
    (hu : 0 ≤ z.u) (e : thin z i j v w l = true) (hx : Exhaust g c f b) : False := by
  let a := pt c f b i
  let d' := pt c f b j
  let G := fun k => k == i || k == j || edge z.u v w l (z.atP i) (z.atP j) (z.atP k)
  unfold thin at e
  have e' : ((((decide (0 < l) && decide (ds z.u v w ≤ S*Cert.sq l)) &&
    decide (i < 5)) && decide (j < 5)) && i != j) && G 0 && G 1 && G 2 && G 3 && G 4 = true := e
  simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at e'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl,hd⟩,hi⟩,hj⟩,hne⟩,a0⟩,a1⟩,a2⟩,a3⟩,a4⟩ := e'
  have aux (k : ℕ) (hk : k < 5) (ki : k ≠ i) (kj : k ≠ j) :
      0 ≤ area a d' (pt c f b k) ∧ area a d' (pt c f b k) * l * S < axis z.u v w a d' := by
    have gk : G k = true := by interval_cases k <;> assumption
    simp only [G,Bool.or_eq_true,beq_iff_eq,ki,kj,false_or] at gk
    exact edge_ok hl gk (h.pt_mem i).1 (h.pt_mem j).1 (h.pt_mem k).1
  have ex : ∃ k : ℕ, k < 5 ∧ k ≠ i ∧ k ≠ j := by
    by_cases p : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0,by omega⟩
    by_cases q : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  obtain ⟨k,hk,ki,kj⟩ := ex
  have ht : (0:ℝ) < l := by exact_mod_cast hl
  have hp := lt_of_le_of_lt (mul_nonneg (mul_nonneg (aux k hk ki kj).1 ht.le) spos.le) (aux k hk ki kj).2
  obtain ⟨hd',hh⟩ := axis_bound (by exact_mod_cast hu) h.lo hd hl hp
  have allp (p) (ep : p ∈ g.X) : 0 ≤ area a d' p ∧ area a d' p < M * Real.sqrt (d g.u a d') := by
    obtain ⟨k',hk',rfl⟩ := hx p ep
    by_cases e1 : k' = i ∨ k' = j
    · have hzero : area a d' (pt c f b k') = 0 := by rcases e1 with rfl|rfl <;> simp [a,d',area]
      rw [hzero];exact ⟨le_rfl,mul_pos mpos (Real.sqrt_pos.mpr hd')⟩
    push Not at e1
    obtain ⟨lo,up'⟩ := aux k' hk' e1.1 e1.2
    exact ⟨lo,lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right (up'.trans_le hh) spos.le) ht.le⟩
  have eq : g.u*(a.2-d'.2)^2+(d'.1-a.1)^2 = d g.u a d' := by unfold d; ring
  obtain ⟨p,hp',q,hq',wide⟩ := g.wide (a.2-d'.2) (d'.1-a.1) (eq.symm ▸ hd')
  rw [eq] at wide
  have t := (allp p hp').2
  have s := (allp q hq').1
  unfold area at t s;unfold dot at wide;linarith

def Near (g : Config) := ∃ (z : Box) (c f b : P), Fits g z c f b ∧ Exhaust g c f b ∧ small z = true

theorem check_ok (h : Fits g z c f b) {n : Band} {closed : Bool} {t : WTree}
    (e : checkW z n closed t = true) (lead : n.a < dot n.x n.y b)
    (ex : closed = true → Exhaust g c f b) : Near g := by
  induction t generalizing z b n closed with
  | no k i j => exact (bad_ok h lead e).elim
  | split i y m l r il ir =>
    simp only [checkW,Bool.and_eq_true] at e
    exact (h.split i y m).elim (fun a => il a e.1 lead ex) (fun a => ir a e.2 lead ex)
  | strip w a =>
    simp only [checkW,Bool.and_eq_true,Bool.or_eq_true] at e
    rcases e.2 with v|v
    · obtain ⟨p,hp,r,_⟩ := narrow_ok h e.1
      exact (exhausted (ex v) hp r).elim
    exact (strip_ok h e.1 v).elim
  | force w B a t ih =>
    simp only [checkW,Bool.and_eq_true] at e
    obtain ⟨p,hl,hp⟩ := force_ok h e.1.1.2 e.1.2
    exact ih hp e.2 hl (by simp)
  | «seal» a t ih =>
    simp only [checkW,Bool.and_eq_true] at e
    exact ih h e.2 lead (fun _ => exhaust_ok h e.1)
  | side i j v w l =>
    simp only [checkW,Bool.and_eq_true,decide_eq_true_eq] at e
    exact (thin_ok h e.1.2 e.2 (ex e.1.1)).elim
  | done =>
    simp only [checkW,Bool.and_eq_true] at e
    exact ⟨z,c,f,b,h,ex e.1,e.2⟩


