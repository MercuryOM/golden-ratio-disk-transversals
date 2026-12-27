import Hull
noncomputable section
namespace Golden
open Set

lemma compact_transfer {X : Set P} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ Y ⊆ X, Y.Finite → Trans Y r) : Trans X r := by
  classical
  rcases X.eq_empty_or_nonempty with hx|⟨a,ha⟩
  · subst X;exact h ∅ (Set.Subset.refl _) finite_empty
  let box : Set (P × ℝ) := (Icc (-1) 1 ×ˢ Icc (-1) 1) ×ˢ Icc (-r) r
  have cp : IsCompact box := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  let J : X → Set (P × ℝ) := fun p => {z | z.1.1^2+z.1.2^2 = 1 ∧
    |dot z.1.1 z.1.2 p - (dot z.1.1 z.1.2 a + z.2)| ≤ r}
  have cl (p : X) : IsClosed (J p) := by
    unfold J
    simp only [dot,setOf_and]
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  have fp (s : Finset X) : (box ∩ ⋂ p ∈ s, J p).Nonempty := by
    let Y := insert a (Subtype.val '' (s : Set X))
    have sub : Y ⊆ X := by
      rintro p (rfl|⟨q,_,rfl⟩)
      · exact ha
      · exact q.property
    obtain ⟨x,y,t,hn,g⟩ := h Y sub ((s.finite_toSet.image _).insert _)
    let u := Real.sqrt (x^2+y^2)
    have hu : 0 < u := Real.sqrt_pos.mpr hn
    have eq : u^2 = x^2+y^2 := Real.sq_sqrt hn.le
    have hn' : (x/u)^2+(y/u)^2 = 1 := by
      rw [div_pow,div_pow,← add_div,← eq,div_self (sq_pos_of_pos hu).ne']
    have aux (p : P) (hp : p ∈ Y) : |dot (x/u) (y/u) p - t/u| ≤ r := by
      have e := (line_hit p hr hn t).mp (g p hp)
      rw [show dot (x/u) (y/u) p - t/u = (dot x y p - t)/u by unfold dot;ring,
        abs_div,abs_of_pos hu]
      exact (div_le_iff₀ hu).mpr e
    refine ⟨((x/u,y/u),t/u-dot (x/u) (y/u) a),?_,?_⟩
    · have v := abs_le.mp (aux a (by exact Or.inl rfl))
      refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨?_,?_⟩⟩
      all_goals dsimp <;> nlinarith [sq_nonneg (x/u),sq_nonneg (y/u)]
    · apply mem_iInter₂.mpr
      intro p hp
      refine ⟨hn',?_⟩
      dsimp
      rw [add_sub_cancel]
      exact aux _ (.inr ⟨p,hp,rfl⟩)
  obtain ⟨⟨⟨x,y⟩,t⟩,_,e⟩ := cp.inter_iInter_nonempty J cl fp
  have e1 : x^2+y^2 = 1 := (mem_iInter.mp e ⟨a,ha⟩).1
  have hn : 0 < x^2+y^2 := by linarith
  refine ⟨x,y,dot x y a+t,hn,fun p hp => ?_⟩
  rw [line_hit p hr hn,e1,Real.sqrt_one,mul_one]
  exact (mem_iInter.mp e ⟨p,hp⟩).2

theorem unrestricted_upper {X : Set P} {r : ℝ} (hr : 0 < r)
    (hs : Apart X r) (ht : Three X r) : Trans X (phi*r) := by
  apply compact_transfer (mul_pos phip hr).le
  intro Y sub fin
  exact upper fin hr (fun p hp q hq => hs p (sub hp) q (sub hq))
    (fun p hp q hq s hss => ht p (sub hp) q (sub hq) s (sub hss))

def Universal (l : ℝ) := 0 ≤ l ∧ ∀ (X : Set P) (r : ℝ), 0 < r →
  Apart X r → Three X r → Trans X (l*r)
theorem all_families : IsLeast {l | Universal l} ((1+Real.sqrt 5)/2) := by
  constructor
  · rw [← phi_def];exact ⟨phip.le,fun _ _ hr => unrestricted_upper hr⟩
  intro l hl
  exact golden_ratio.2 (show Valid l from ⟨hl.1,fun X _ => hl.2 X⟩)
#print axioms compact_transfer
#print axioms unrestricted_upper
#print axioms all_families
