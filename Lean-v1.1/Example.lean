import Support
noncomputable section
namespace Golden
lemma base_strip {p q s : P} {w : ℝ} (hw : 0 ≤ w) (ne : p ≠ q)
    (h : area p q s ^2 ≤ w^2*d 1 p q) : Strip {p,q,s} w := by
  let x := p.2-q.2
  let y := q.1-p.1
  have e : x^2+y^2 = d 1 p q := by unfold x y d;ring
  have ht := dpos ne
  have t : |area p q s| ≤ w*Real.sqrt (d 1 p q) := by
    rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg hw (Real.sqrt_nonneg _)),sq_abs,mul_pow,Real.sq_sqrt ht.le]
    exact h
  have eq : dot x y p = dot x y q := by unfold x y dot;ring
  have a : dot x y s-dot x y p = area p q s := by unfold x y dot area;ring
  refine ⟨x,y,e.symm ▸ ht,?_⟩
  intro u hu v hv
  rw [e]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> linarith [abs_le.mp t]

lemma area_three {X : Set P} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ p ∈ X, ∀ q ∈ X, ∀ s ∈ X, p ≠ q → p ≠ s → q ≠ s → triOK 1 (2*r) p q s) : Three X r := by
  intro p hp q hq s hs pq ps qs
  apply (trans_strip (by simp) hr).mpr
  rcases h p hp q hq s hs pq ps qs with e|e|e
  · exact base_strip (by positivity) pq e
  · have a : area p s q = -area p q s := by unfold area;ring
    rw [show ({p,q,s} : Set P) = {p,s,q} by ext;simp;tauto]
    apply base_strip (by positivity) ps;rw [a,neg_sq];exact e
  · rw [show ({p,q,s} : Set P) = {q,s,p} by ext;simp;tauto]
    apply base_strip (by positivity) qs;rw [← area_cyc p];exact e

lemma five_finite : vertices.Finite := by
  have e : vertices = {(0,0),(1,0),F,B,C} := by ext; simp [vertices,pent]
  rw [e];simp

lemma lengths : d stdU (0,0) F = k^2 ∧ d stdU F (1,0) = k^2 ∧ d stdU (1,0) B = k^2 ∧
    d stdU B C = k^2 ∧ d stdU C (0,0) = k^2 ∧ d stdU (0,0) (1,0) = 1 ∧
    d stdU (0,0) B = 1 ∧ d stdU (1,0) C = 1 ∧ d stdU F B = 1 ∧ d stdU F C = 1 := by
  simp only [d,F,B,C,stdU]
  repeat' first | constructor | linarith only [ksq,power3,power4]

lemma sep5 (p : P) (hp : p ∈ vertices) (q : P) (hq : q ∈ vertices) (ne : p ≠ q) :
    stdU < d stdU p q := by
  obtain ⟨a,b,c,e,f,g,h,i,j,l⟩ := lengths
  change pent p at hp
  change pent q at hq
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | solve | simp only [a,b,c,e,f,g,h,i,j,l];first | exact std_small | exact std_short
          | rw [d_comm];simp only [a,b,c,e,f,g,h,i,j,l];first | exact std_small | exact std_short

set_option maxHeartbeats 4000000 in
lemma tri5 (p : P) (hp : p ∈ vertices) (q : P) (hq : q ∈ vertices) (s : P) (hs : s ∈ vertices)
    (pq : p ≠ q) (ps : p ≠ s) (qs : q ≠ s) : triOK stdU 1 p q s := by
  obtain ⟨_,_,_,_,_,d01,d03,d14,d23,d24⟩ := lengths
  have t012 : triOK stdU 1 (0,0) (1,0) F := by
    left
    rw [d01]
    simp only [area,F,B,C];linarith only [ksq,power3,power4,kl,ku]
  have t013 : triOK stdU 1 (0,0) (1,0) B := by
    left
    rw [d01]
    simp only [area,F,B,C];linarith only [ksq,power3,power4,kl,ku]
  have t014 : triOK stdU 1 (0,0) (1,0) C := by
    left
    rw [d01]
    simp only [area,F,B,C];linarith only [ksq,power3,power4,kl,ku]
  have t023 : triOK stdU 1 (0,0) F B := by
    right;left
    rw [d03]
    simp only [area,F,B,C];linarith only [ksq,power3,power4,kl,ku]
  have t024 : triOK stdU 1 (0,0) F C := by
    right;right
    rw [d24]
    simp only [area,F,B,C];linarith only [ksq,power3,power4,kl,ku]
  have t034 : triOK stdU 1 (0,0) B C := by
    left
    rw [d03]
    simp only [area,F,B,C];linarith only [ksq,power3,power4,kl,ku]
  have t123 : triOK stdU 1 (1,0) F B := by
    right;right
    rw [d23]
    simp only [area,F,B,C];linarith only [ksq,power3,power4,kl,ku]
  have t124 : triOK stdU 1 (1,0) F C := by
    right;left
    rw [d14]
    simp only [area,F,B,C];linarith only [ksq,power3,power4,kl,ku]
  have t134 : triOK stdU 1 (1,0) B C := by
    right;left
    rw [d14]
    simp only [area,F,B,C];linarith only [ksq,power3,power4,kl,ku]
  have t234 : triOK stdU 1 F B C := by
    left
    rw [d23]
    simp only [area,F,B,C];linarith only [ksq,power3,power4,kl,ku]
  change pent p at hp
  change pent q at hq
  change pent s at hs
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl|rfl <;>
    rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (ps rfl).elim
  · exact (qs rfl).elim
  · exact t012
  · exact t013
  · exact t014
  · exact (ps rfl).elim
  · exact (cyc (cyc (flip t012)))
  · exact (qs rfl).elim
  · exact t023
  · exact t024
  · exact (ps rfl).elim
  · exact (cyc (cyc (flip t013)))
  · exact (cyc (cyc (flip t023)))
  · exact (qs rfl).elim
  · exact t034
  · exact (ps rfl).elim
  · exact (cyc (cyc (flip t014)))
  · exact (cyc (cyc (flip t024)))
  · exact (cyc (cyc (flip t034)))
  · exact (qs rfl).elim
  · exact (qs rfl).elim
  · exact (ps rfl).elim
  · exact (flip t012)
  · exact (flip t013)
  · exact (flip t014)
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (cyc (cyc t012))
  · exact (ps rfl).elim
  · exact (qs rfl).elim
  · exact t123
  · exact t124
  · exact (cyc (cyc t013))
  · exact (ps rfl).elim
  · exact (cyc (cyc (flip t123)))
  · exact (qs rfl).elim
  · exact t134
  · exact (cyc (cyc t014))
  · exact (ps rfl).elim
  · exact (cyc (cyc (flip t124)))
  · exact (cyc (cyc (flip t134)))
  · exact (qs rfl).elim
  · exact (qs rfl).elim
  · exact (cyc t012)
  · exact (ps rfl).elim
  · exact (flip t023)
  · exact (flip t024)
  · exact (cyc (flip t012))
  · exact (qs rfl).elim
  · exact (ps rfl).elim
  · exact (flip t123)
  · exact (flip t124)
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (cyc (cyc t023))
  · exact (cyc (cyc t123))
  · exact (ps rfl).elim
  · exact (qs rfl).elim
  · exact t234
  · exact (cyc (cyc t024))
  · exact (cyc (cyc t124))
  · exact (ps rfl).elim
  · exact (cyc (cyc (flip t234)))
  · exact (qs rfl).elim
  · exact (qs rfl).elim
  · exact (cyc t013)
  · exact (cyc t023)
  · exact (ps rfl).elim
  · exact (flip t034)
  · exact (cyc (flip t013))
  · exact (qs rfl).elim
  · exact (cyc t123)
  · exact (ps rfl).elim
  · exact (flip t134)
  · exact (cyc (flip t023))
  · exact (cyc (flip t123))
  · exact (qs rfl).elim
  · exact (ps rfl).elim
  · exact (flip t234)
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (cyc (cyc t034))
  · exact (cyc (cyc t134))
  · exact (cyc (cyc t234))
  · exact (ps rfl).elim
  · exact (qs rfl).elim
  · exact (qs rfl).elim
  · exact (cyc t014)
  · exact (cyc t024)
  · exact (cyc t034)
  · exact (ps rfl).elim
  · exact (cyc (flip t014))
  · exact (qs rfl).elim
  · exact (cyc t124)
  · exact (cyc t134)
  · exact (ps rfl).elim
  · exact (cyc (flip t024))
  · exact (cyc (flip t124))
  · exact (qs rfl).elim
  · exact (cyc t234)
  · exact (ps rfl).elim
  · exact (cyc (flip t034))
  · exact (cyc (flip t134))
  · exact (cyc (flip t234))
  · exact (qs rfl).elim
  · exact (ps rfl).elim
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (pq rfl).elim
  · exact (pq rfl).elim
