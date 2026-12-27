import Shape
noncomputable section
namespace Golden
def stdU := (2-k)/4
def F : P := (1/2,-k)
def B : P := ((1+k)/2,1)
def C : P := ((1-k)/2,1)
def pent (p : P) : Prop := p = (0,0) ∨ p = (1,0) ∨ p = F ∨ p = B ∨ p = C
lemma height {X : Set P} {u : ℝ} (hw : W X u phi) (hu : 0 < u) (p q r : P)
    (hd : 0 ≤ area p q r) (h : ∀ t ∈ X, 0 ≤ area p q t ∧ area p q t ≤ area p q r) :
    (2+k)*d u p q - area p q r^2 ≤ 0 := by
  have hn : 0 ≤ d u p q := by unfold d;positivity
  rcases hn.eq_or_lt with e|e
  · rw [← e];nlinarith [sq_nonneg (area p q r)]
  have id : u*(p.2-q.2)^2+(q.1-p.1)^2 = d u p q := by unfold d;ring
  obtain ⟨s,hs,t,ht,v⟩ := hw (p.2-q.2) (q.1-p.1) (id.symm ▸ e)
  rw [id] at v
  have z : phi * Real.sqrt (d u p q) ≤ area p q r := by
    have a := (h s hs).2
    have b := (h t ht).1
    unfold area at *; unfold dot at v;linarith
  have y := pow_le_pow_left₀ (mul_nonneg phip.le (Real.sqrt_nonneg _)) z 2
  rw [mul_pow,phisq,Real.sq_sqrt e.le] at y
  exact sub_nonpos.mpr y

def I (x l h : ℝ) := l ≤ x ∧ x ≤ h
lemma times {x y l h a b : ℝ} (r : I x l h) (s : I y a b) (hl : 0 ≤ l) (ha : 0 ≤ a) :
    l*a ≤ x*y ∧ x*y ≤ h*b :=
  ⟨mul_le_mul r.1 s.1 ha (hl.trans r.1),mul_le_mul r.2 s.2 (ha.trans s.1) (hl.trans (r.1.trans r.2))⟩

set_option maxHeartbeats 5000000 in
theorem unique {X : Set P} {u : ℝ} (hu : 0 < u) (hd : Diameter X u)
    (ht : Triangles X u) (hw : W X u phi) {a b c : P} (e : Boxed X u a b c) :
    u = stdU ∧ ∀ p, p ∈ X ↔ pent p := by
  have g := Rigid.rigidity k (u-(2-k)/4) (c.1-(1-k)/2) (c.2-1) (a.1-1/2) (a.2+k)
    (b.1-(1+k)/2) (b.2-1) ksq (by linarith [kl]) (by linarith [ku])
    (by simp only [max_le_iff];exact ⟨e.U,e.X1,e.Y,e.A,e.H,e.B,e.J⟩)
  dsimp only at g
  rw [add_sub_cancel,add_sub_cancel,add_sub_cancel,add_sub_cancel,add_sub_cancel,
    add_sub_cancel,show -k + (a.2+k) = a.2 by ring,Prod.mk.eta,Prod.mk.eta,Prod.mk.eta] at g
  have ax : I a.1 (499/1000) (501/1000) := by unfold I;constructor <;> linarith [abs_le.mp e.A]
  have ay : I (-a.2) (617/1000) (619/1000) := by unfold I;constructor <;> linarith [abs_le.mp e.H,kl,ku]
  have bx : I b.1 (808/1000) (810/1000) := by unfold I;constructor <;> linarith [abs_le.mp e.B,kl,ku]
  have by' : I b.2 (999/1000) 1 := by exact ⟨by linarith [abs_le.mp e.J],e.bt⟩
  have cx : I c.1 (190/1000) (192/1000) := by unfold I;constructor <;> linarith [abs_le.mp e.X1,kl,ku]
  have cy : I c.2 (999/1000) 1 := by exact ⟨by linarith [abs_le.mp e.Y],e.ct⟩
  have ab := times ax by' (by norm_num) (by norm_num)
  have ba := times bx ay (by norm_num) (by norm_num)
  have ac := times ax cy (by norm_num) (by norm_num)
  have ca := times cx ay (by norm_num) (by norm_num)
  have bc := times bx cy (by norm_num) (by norm_num)
  have cb := times cx by' (by norm_num) (by norm_num)
  unfold I at ax ay bx by' cx cy
  have h1 := height hw hu (1,0) b (0,0) (by simp [area];linarith) (by
    intro t h; rcases e.full t h with rfl|rfl|rfl|rfl|rfl <;> constructor <;> simp only [area] <;>
      linarith only [ax,ay,bx,by',cx,cy,ab,ba,bc,cb])
  have h2 := height hw hu b c a (by unfold area;linarith) (by
    intro t h; rcases e.full t h with rfl|rfl|rfl|rfl|rfl <;> constructor <;>
      simp only [area] <;> linarith only [ax,ay,bx,by',cx,cy,ab,ba,ac,ca,bc,cb])
  have h3 := height hw hu c (0,0) (1,0) (by simp [area];linarith) (by
    intro t h; rcases e.full t h with rfl|rfl|rfl|rfl|rfl <;> constructor <;>
      simp only [area] <;> linarith only [ax,ay,bx,by',cx,cy,ac,ca,bc,cb])
  have uh : u ≤ 1/2 := by linarith [abs_le.mp e.U,kl]
  have t1 : d u (0,0) a ≤ 1/2 := by
    simp only [d];nlinarith only [ax,ay,mul_le_mul_of_nonneg_right uh (sq_nonneg a.2)]
  have t2 : d u a (1,0) ≤ 1/2 := by
    simp only [d];nlinarith only [ax,ay,mul_le_mul_of_nonneg_right uh (sq_nonneg a.2)]
  have t3 : 9/10 ≤ area (0,0) a b := by simp only [area];linarith
  have t4 : 9/10 ≤ area a (1,0) c := by simp only [area];linarith
  have t5 := ht _ e.oX _ e.aX _ e.bX
  have t6 := ht _ e.aX _ e.eX _ e.cX
  simp only [triOK,one_pow,one_mul] at t5 t6
  rw [d_comm u (0,0) b] at t5
  rw [d_comm u a c] at t6
  specialize g h1 h2 h3 (sub_nonpos.mpr e.ct) (sub_nonpos.mpr e.bt)
    (sub_nonpos.mpr (hd _ e.eX _ e.cX)) (sub_nonpos.mpr (hd _ e.bX _ e.oX))
    (by simp only [sub_nonpos];rcases t5 with z|z|z <;> first | exact .inl z | exact .inr z | exfalso;nlinarith only [t1,t3,z])
    (by simp only [sub_nonpos];rcases t6 with z|z|z <;> first | exact .inl z | exact .inr z | exfalso;nlinarith only [t2,t4,z])
  obtain ⟨u0,x0,y0,a0,h0,b0,j0⟩ := g
  have aa : a = F := Prod.ext (by simp [F];linarith) (by simp [F];linarith)
  have bb : b = B := Prod.ext (by simp [B];linarith) (by simp [B];linarith)
  have cc : c = C := Prod.ext (by simp [C];linarith) (by simp [C];linarith)
  subst a b c
  refine ⟨sub_eq_zero.mp u0,fun p => ⟨e.full p,?_⟩⟩
  rintro (rfl|rfl|rfl|rfl|rfl)
  exact e.oX
  exact e.eX
  exact e.aX
  exact e.bX
  exact e.cX

