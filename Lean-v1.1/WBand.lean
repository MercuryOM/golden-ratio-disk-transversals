import Inside
noncomputable section
namespace Golden.Sep
open Cert
variable {g : Config} {z : Box} {c f b : P}
lemma narrow_ok (h : Fits g z c f b) {n : Band} (e : narrow z n = true) :
    ∃ p ∈ g.X, Rest c f b p ∧
      (dot n.x n.y p > n.a ∨ dot (-n.x) (-n.y) p > n.b) := by
  simp only [narrow,Bool.and_eq_true,decide_eq_true_eq,each] at e
  obtain ⟨hs,⟨⟨⟨ho,he⟩,hc⟩,hf⟩,hb⟩ := e
  have h1 := Int.cast_lt (R:=ℝ) |>.mpr hs
  rw [Int.cast_mul,Int.cast_mul,cast_ds,Cert.sq,Cert.sq,Int.cast_mul,Int.cast_mul,Int.cast_add] at h1
  have h2 : ((n.a:ℝ)+n.b)^2 < (M:ℝ)^2 * (g.u*(n.x:ℝ)^2+(n.y:ℝ)^2) := by
    apply lt_of_mul_lt_mul_left _ spos.le
    nlinarith only [h1,mul_le_mul_of_nonneg_left h.lo
      (mul_nonneg (sq_nonneg (M:ℝ)) (sq_nonneg (n.x:ℝ)))]
  have h3 := pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg _) h2) (sq_nonneg _)
  obtain ⟨p,hp,q,hq,w⟩ := g.wide n.x n.y h3
  have h4 := Real.sq_sqrt h3.le
  have h5 : (n.a:ℝ)+n.b < M*Real.sqrt (g.u*(n.x:ℝ)^2+(n.y:ℝ)^2) := by
    have hm := mpos
    have t := Real.sqrt_pos.mpr h3
    nlinarith only [h2,congrArg (fun s : ℝ => (M:ℝ)^2*s) h4,mul_pos hm t]
  have a1 (i : ℕ) : n.inside (z.atP i) = true := by
    match i with
    | 0 => exact ho
    | 1 => exact he
    | 2 => exact hc
    | 3 => exact hf
    | _+4 => exact hb
  have a2 (i : ℕ) : dot n.x n.y (pt c f b i) ≤ n.a ∧
      dot (-n.x) (-n.y) (pt c f b i) ≤ n.b := by
    have r := a1 i
    simp only [Band.inside,Bool.and_eq_true,decide_eq_true_eq] at r
    have k := high_ok (h.pt_mem i).1 (-n.x) (-n.y)
    rw [Int.cast_neg,Int.cast_neg] at k
    exact ⟨(high_ok (h.pt_mem i).1 _ _).trans (by exact_mod_cast r.1), k.trans (by exact_mod_cast r.2)⟩
  by_cases e : dot n.x n.y p > n.a
  · exact ⟨p,hp,fun i k => e.not_ge (k.symm ▸ (a2 i).1),.inl e⟩
  have t : dot (-n.x) (-n.y) q > n.b := by unfold dot at *;linarith
  exact ⟨q,hq,fun i k => t.not_ge (k.symm ▸ (a2 i).2),.inr t⟩

lemma force_ok (h : Fits g z c f b) {n : Band} {B : R} {a : Scan}
    (e : narrow z n = true)
    (t : seeW z (fun q => decide (q.high (-n.x) (-n.y) ≤ n.b) &&
      (decide (q.high n.x n.y ≤ n.a) || q.sub B)) z.world a = true) :
    ∃ p, n.a < dot n.x n.y p ∧ Fits g {z with b := B, five := true} c f p := by
  obtain ⟨p,hp,r,v⟩ := narrow_ok h e
  obtain ⟨q,hq,s⟩ := see_ok h hp r (h.world hp) t
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at s
  have t1 := high_ok hq (-n.x) (-n.y)
  rw [Int.cast_neg,Int.cast_neg] at t1
  have t2 : dot n.x n.y p > n.a := v.resolve_right
    (not_lt_of_ge (t1.trans (by exact_mod_cast s.1)))
  have a1 := s.2.resolve_left (fun l => t2.not_ge ((high_ok hq _ _).trans (by exact_mod_cast l)))
  refine ⟨p,t2,{ h with bm := sub_ok hq a1, bX := hp, unique := ?_ }⟩
  intro i j hi hj ne _
  change pt c f p i ≠ pt c f p j
  have aux (k : ℕ) (hk : k < 4) : pt c f p k = pt c f b k := by interval_cases k <;> rfl
  by_cases ei : i = 4
  · subst i; rw [aux j (by omega)];exact r j
  by_cases ej : j = 4
  · subst j; rw [aux i (by omega)];exact (r i).symm
  rw [aux i (by omega),aux j (by omega)]
  exact h.unique i j hi hj ne (.inr ⟨by omega,by omega⟩)

lemma strip_ok (h : Fits g z c f b) {n : Band} {a : Scan}
    (e : narrow z n = true) (t : seeW z n.inside z.world a = true) : False := by
  obtain ⟨p,hp,r,v⟩ := narrow_ok h e
  obtain ⟨q,hq,s⟩ := see_ok h hp r (h.world hp) t
  simp only [Band.inside,Bool.and_eq_true,decide_eq_true_eq] at s
  have t1 := high_ok hq (-n.x) (-n.y)
  rw [Int.cast_neg,Int.cast_neg] at t1
  exact v.elim (fun t2 => t2.not_ge ((high_ok hq _ _).trans (by exact_mod_cast s.1)))
    (fun t2 => t2.not_ge (t1.trans (by exact_mod_cast s.2)))

def Exhaust (g : Config) (c f b : P) := ∀ p ∈ g.X, ∃ i, i < 5 ∧ p = pt c f b i
lemma exhaust_ok (h : Fits g z c f b) {a : Scan} (t : seeW z (fun _ => false) z.world a = true) :
    Exhaust g c f b := by
  intro p hp
  by_contra! e
  have r : Rest c f b p := by
    intro i; by_cases hi : i < 4
    · exact e i (by omega)
    · have : pt c f b i = pt c f b 4 := by simp [pt,show i ≠ 0 by omega,show i ≠ 1 by omega,
        show i ≠ 2 by omega,show i ≠ 3 by omega]
      rw [this]; exact e 4 (by decide)
  obtain ⟨_,_,v⟩ := see_ok h hp r (h.world hp) t
  contradiction

lemma exhausted (h : Exhaust g c f b) {p : P} (hp : p ∈ g.X) (r : Rest c f b p) : False := by
  obtain ⟨i,_,e⟩ := h p hp
  exact r i e

