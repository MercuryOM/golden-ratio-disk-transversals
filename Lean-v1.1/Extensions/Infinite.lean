import Extension
noncomputable section
namespace Golden
open Set
lemma unbounded {X : Set P} (inf : X.Infinite) {r : ℝ} (hr : 0 < r) (hs : Apart X r)
    (R : ℝ) : ∃ p ∈ X, R < Real.sqrt (d 1 (0,0) p) := by
  by_contra! h
  apply inf
  let K : Set P := Icc (-R) R ×ˢ Icc (-R) R
  have cp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have sub : X ⊆ K := by
    intro p hp
    have u := h p hp
    have t := pow_le_pow_left₀ (Real.sqrt_nonneg _) u 2
    have y := (Real.sqrt_nonneg _).trans u
    rw [Real.sq_sqrt (dd _ _)] at t
    simp only [d] at t
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [sq_nonneg p.1,sq_nonneg p.2]
  let U := fun p : P => {q : P | d 1 q p < r^2}
  have op (p : P) : IsOpen (U p) := by unfold U d;exact isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨s,hc⟩ := cp.elim_finite_subcover U op (by
    intro p _;apply mem_iUnion.mpr;exact ⟨p,by simpa [U,d] using (sq_pos_of_pos hr)⟩)
  have aux (p : P) : (X ∩ U p).Finite := by
    apply Set.Subsingleton.finite
    rintro a ⟨ha,va⟩ b ⟨hb,vb⟩
    change d 1 a p < r^2 at va
    change d 1 b p < r^2 at vb
    by_contra ne
    exact Set.disjoint_left.mp (hs a ha b hb ne) (show p ∈ disk a r from le_of_lt va)
      (show p ∈ disk b r from le_of_lt vb)
  apply (s.finite_toSet.biUnion (fun i _ => aux i)).subset
  intro p hp
  obtain ⟨i,hi,v⟩ := mem_iUnion₂.mp (hc (sub hp))
  exact mem_iUnion₂.mpr ⟨i,hi,hp,v⟩

lemma norm_bound {p q : P} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (a : d 1 (0,0) p ≤ s^2) (b : d 1 (0,0) q ≤ t^2) :
    d 1 p q ≤ (s+t)^2 ∧ |area (0,0) p q| ≤ s*t := by
  have m := mul_le_mul a b (dd _ _) (sq_nonneg _)
  have u := mul_nonneg hs ht
  simp only [d] at a b m
  have w : -(s*t) ≤ p.1*q.1+p.2*q.2 := by
    nlinarith only [m,u,sq_nonneg (p.1*q.2-p.2*q.1)]
  constructor
  · unfold d;linarith only [a,b,w]
  · rw [← sq_le_sq₀ (abs_nonneg _) u,sq_abs];simp only [area]
    nlinarith only [m,sq_nonneg (p.1*q.1+p.2*q.2)]

lemma infinite_smaller {X : Set P} (inf : X.Infinite) {r : ℝ} (hr : 0 < r)
    (hs : Apart X r) (ht : Three X r) : Trans X (3/2*r) := by
  apply compact_transfer (by positivity)
  intro Y sub fin
  rcases Y.eq_empty_or_nonempty with e|ne
  · subst Y;exact ⟨1,0,0,by norm_num,by simp⟩
  obtain ⟨a,ha,hm⟩ := maximum fin ne (fun p => d 1 (0,0) p)
  let D := Real.sqrt (d 1 (0,0) a)
  have hd : 0 ≤ D := Real.sqrt_nonneg _
  have b (p) (hp : p ∈ Y) : d 1 (0,0) p ≤ D^2 :=
    (hm p hp).trans_eq (Real.sq_sqrt (dd _ _)).symm
  obtain ⟨z,hz,v⟩ := unbounded inf hr hs ((2*r*D+D^2)/r+D+1)
  let T := Real.sqrt (d 1 (0,0) z)
  have vt : (2*r*D+D^2)/r+D+1 < T := v
  have lt : D < T := by linarith [show 0 ≤ (2*r*D+D^2)/r by positivity]
  have tp := hd.trans_lt lt
  have big : 2*r*D+D^2 < T*r := (div_lt_iff₀ hr).mp (by linarith only [vt,hd])
  have z2 : d 1 (0,0) z = T^2 := (Real.sq_sqrt (dd _ _)).symm
  have zn : (-z.2)^2+z.1^2=T^2 := by rw [← z2];simp only [d];ring
  rw [trans_strip fin (by positivity)]
  refine ⟨-z.2,z.1,zn.symm ▸ sq_pos_of_pos tp,?_⟩
  intro p hp q hq
  have bp := b p hp
  have bq := b q hq
  have pz := (norm_bound hd tp.le bp z2.le).1
  have qz := (norm_bound hd tp.le bq z2.le).1
  obtain ⟨pq,ar⟩ := norm_bound hd hd bp bq
  have pq' := pq.trans (pow_le_pow_left₀ (by linarith) (show D+D ≤ D+T by linarith) 2)
  have det : |area p q z| ≤ 2*r*(D+T) := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow]
    rcases three_area hr.le ht p (sub hp) q (sub hq) z hz with t|t|t
    · exact t.trans (mul_le_mul_of_nonneg_left pq' (sq_nonneg _))
    · exact t.trans (mul_le_mul_of_nonneg_left pz (sq_nonneg _))
    · exact t.trans (mul_le_mul_of_nonneg_left qz (sq_nonneg _))
  rw [zn,Real.sqrt_sq tp.le]
  simp only [abs_le,area,dot] at det ar ⊢
  linarith

theorem equality_all {X : Set P} {r : ℝ} (hr : 0 < r)
    (hs : Apart X r) (ht : Three X r) : Critical X r ↔ Regular X (2*r) := by
  rcases X.finite_or_infinite with fin|inf
  · exact equality fin hr hs ht
  have lt : (3:ℝ)/2 < phi := by unfold phi;linarith [kl]
  constructor
  · intro h
    exact (h.2 (3/2) (by norm_num) lt (infinite_smaller inf hr hs ht)).elim
  · rintro ⟨f,hf,hx⟩
    have fi : (f '' X).Finite := hx.symm ▸ (show {p | pent p}.Finite from five_finite)
    exact (inf (fi.of_finite_image hf.injective.injOn)).elim
#print axioms infinite_smaller
#print axioms equality_all

