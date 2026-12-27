import Rows0
import Rows1
import Rows2
noncomputable section
namespace Golden.Rigid
open G0 G1 G2
set_option maxHeartbeats 4000000
theorem finish7_9 (U X Y A H B J t : ℝ) (ht : 0 < t) (hm : t = (max |U| (max |X| (max |Y| (max |A| (max |H| (max |B| |J|)))))))
    (h0 : (1309017/500000 * U + -249999993711/250000000000 * B + -95491506289/500000000000 * J) ≤ t/20)
    (h1 : (1943407913/62500000000000000 * X + -77254251943407913/125000000000000000 * Y + 77254251943407913/62500000000000000 * H + -1943407913/62500000000000000 * B + -77254251943407913/125000000000000000 * J) ≤ t/20)
    (h2 : (1309017/500000 * U + 249999993711/250000000000 * X + -95491506289/500000000000 * Y) ≤ t/20)
    (h3 : (1 * Y) ≤ t/20)
    (h4 : (1 * J) ≤ t/20)
    (h5 : (1 * U + -809017/500000 * X + 690983/1000000 * Y) ≤ t/20)
    (h6 : (1 * U + 809017/500000 * B + 690983/1000000 * J) ≤ t/20)
    (h7 : (-654508506289/250000000000 * U + 654508506289/250000000000 * A + -125000008232407913/250000000000000000 * H + 77254251943407913/125000000000000000 * B + -29508493711/250000000000 * J) ≤ t/20)
    (h9 : (-1 * U + 47745748056592087/125000000000000000 * X + 154508506289/500000000000 * Y + -500000006289/250000000000 * A + -404508505087907913/250000000000000000 * H) ≤ t/20) : False := by
  have e : (max |U| (max |X| (max |Y| (max |A| (max |H| (max |B| |J|)))))) < t := by
    simp only [max_lt_iff,abs_lt]
    repeat' first | constructor | linarith only [ht,h0,h1,h2,h3,h4,h5,h6,h7,h9]
  exact (lt_irrefl t) (hm.symm ▸ e)
theorem finish7_10 (U X Y A H B J t : ℝ) (ht : 0 < t) (hm : t = (max |U| (max |X| (max |Y| (max |A| (max |H| (max |B| |J|)))))))
    (h0 : (1309017/500000 * U + -249999993711/250000000000 * B + -95491506289/500000000000 * J) ≤ t/20)
    (h1 : (1943407913/62500000000000000 * X + -77254251943407913/125000000000000000 * Y + 77254251943407913/62500000000000000 * H + -1943407913/62500000000000000 * B + -77254251943407913/125000000000000000 * J) ≤ t/20)
    (h2 : (1309017/500000 * U + 249999993711/250000000000 * X + -95491506289/500000000000 * Y) ≤ t/20)
    (h3 : (1 * Y) ≤ t/20)
    (h4 : (1 * J) ≤ t/20)
    (h5 : (1 * U + -809017/500000 * X + 690983/1000000 * Y) ≤ t/20)
    (h6 : (1 * U + 809017/500000 * B + 690983/1000000 * J) ≤ t/20)
    (h7 : (-654508506289/250000000000 * U + 654508506289/250000000000 * A + -125000008232407913/250000000000000000 * H + 77254251943407913/125000000000000000 * B + -29508493711/250000000000 * J) ≤ t/20)
    (h10 : (-654508506289/250000000000 * U + -77254251943407913/125000000000000000 * X + -29508493711/250000000000 * Y + -654508506289/250000000000 * A + -125000008232407913/250000000000000000 * H) ≤ t/20) : False := by
  have e : (max |U| (max |X| (max |Y| (max |A| (max |H| (max |B| |J|)))))) < t := by
    simp only [max_lt_iff,abs_lt]
    repeat' first | constructor | linarith only [ht,h0,h1,h2,h3,h4,h5,h6,h7,h10]
  exact (lt_irrefl t) (hm.symm ▸ e)
theorem finish8_9 (U X Y A H B J t : ℝ) (ht : 0 < t) (hm : t = (max |U| (max |X| (max |Y| (max |A| (max |H| (max |B| |J|)))))))
    (h0 : (1309017/500000 * U + -249999993711/250000000000 * B + -95491506289/500000000000 * J) ≤ t/20)
    (h1 : (1943407913/62500000000000000 * X + -77254251943407913/125000000000000000 * Y + 77254251943407913/62500000000000000 * H + -1943407913/62500000000000000 * B + -77254251943407913/125000000000000000 * J) ≤ t/20)
    (h2 : (1309017/500000 * U + 249999993711/250000000000 * X + -95491506289/500000000000 * Y) ≤ t/20)
    (h3 : (1 * Y) ≤ t/20)
    (h4 : (1 * J) ≤ t/20)
    (h5 : (1 * U + -809017/500000 * X + 690983/1000000 * Y) ≤ t/20)
    (h6 : (1 * U + 809017/500000 * B + 690983/1000000 * J) ≤ t/20)
    (h8 : (-1 * U + 500000006289/250000000000 * A + -404508505087907913/250000000000000000 * H + -47745748056592087/125000000000000000 * B + 154508506289/500000000000 * J) ≤ t/20)
    (h9 : (-1 * U + 47745748056592087/125000000000000000 * X + 154508506289/500000000000 * Y + -500000006289/250000000000 * A + -404508505087907913/250000000000000000 * H) ≤ t/20) : False := by
  have e : (max |U| (max |X| (max |Y| (max |A| (max |H| (max |B| |J|)))))) < t := by
    simp only [max_lt_iff,abs_lt]
    repeat' first | constructor | linarith only [ht,h0,h1,h2,h3,h4,h5,h6,h8,h9]
  exact (lt_irrefl t) (hm.symm ▸ e)
theorem finish8_10 (U X Y A H B J t : ℝ) (ht : 0 < t) (hm : t = (max |U| (max |X| (max |Y| (max |A| (max |H| (max |B| |J|)))))))
    (h0 : (1309017/500000 * U + -249999993711/250000000000 * B + -95491506289/500000000000 * J) ≤ t/20)
    (h1 : (1943407913/62500000000000000 * X + -77254251943407913/125000000000000000 * Y + 77254251943407913/62500000000000000 * H + -1943407913/62500000000000000 * B + -77254251943407913/125000000000000000 * J) ≤ t/20)
    (h2 : (1309017/500000 * U + 249999993711/250000000000 * X + -95491506289/500000000000 * Y) ≤ t/20)
    (h3 : (1 * Y) ≤ t/20)
    (h4 : (1 * J) ≤ t/20)
    (h5 : (1 * U + -809017/500000 * X + 690983/1000000 * Y) ≤ t/20)
    (h6 : (1 * U + 809017/500000 * B + 690983/1000000 * J) ≤ t/20)
    (h8 : (-1 * U + 500000006289/250000000000 * A + -404508505087907913/250000000000000000 * H + -47745748056592087/125000000000000000 * B + 154508506289/500000000000 * J) ≤ t/20)
    (h10 : (-654508506289/250000000000 * U + -77254251943407913/125000000000000000 * X + -29508493711/250000000000 * Y + -654508506289/250000000000 * A + -125000008232407913/250000000000000000 * H) ≤ t/20) : False := by
  have e : (max |U| (max |X| (max |Y| (max |A| (max |H| (max |B| |J|)))))) < t := by
    simp only [max_lt_iff,abs_lt]
    repeat' first | constructor | linarith only [ht,h0,h1,h2,h3,h4,h5,h6,h8,h10]
  exact (lt_irrefl t) (hm.symm ▸ e)
theorem rigidity (k U X Y A H B J : ℝ) (hk : k^2+k = 1) (kl : 618033/1000000 ≤ k)
    (ku : k ≤ 618035/1000000) (he : (max |U| (max |X| (max |Y| (max |A| (max |H| (max |B| |J|)))))) ≤ 1/8000) :
  let u := (2-k)/4+U
  let a : P := (1/2+A,-k+H)
  let b : P := ((1+k)/2+B,1+J)
  let c : P := ((1-k)/2+X,1+Y)
  (2+k)*d u (1,0) b - area (1,0) b (0,0)^2 ≤ 0 →
    (2+k)*d u b c - area b c a^2 ≤ 0 →
    (2+k)*d u c (0,0) - area c (0,0) (1,0)^2 ≤ 0 →
    Y ≤ 0 →
    J ≤ 0 →
    d u (1,0) c - 1 ≤ 0 →
    d u b (0,0) - 1 ≤ 0 →
    (area (0,0) a b ^ 2 - d u a b ≤ 0 ∨ area (0,0) a b ^ 2 - d u b (0,0) ≤ 0) →
    (area a (1,0) c ^ 2 - d u (1,0) c ≤ 0 ∨ area a (1,0) c ^ 2 - d u c a ≤ 0) →
    U = 0 ∧ X = 0 ∧ Y = 0 ∧ A = 0 ∧ H = 0 ∧ B = 0 ∧ J = 0 := by
  intro u a b c r0 r1 r2 r3 r4 r5 r6 r7 r9
  generalize hm : (max |U| (max |X| (max |Y| (max |A| (max |H| (max |B| |J|)))))) = t at he
  have aux : (max |U| (max |X| (max |Y| (max |A| (max |H| (max |B| |J|)))))) ≤ t := hm.le
  simp only [max_le_iff] at aux
  obtain ⟨hU,hX,hY,hA,hH,hB,hJ⟩ := aux
  have ht : 0 ≤ t := (abs_nonneg _).trans hU
  rcases ht.eq_or_lt with e|e
  · rw [← e] at hU hX hY hA hH hB hJ
    simp only [abs_nonpos_iff] at hU hX hY hA hH hB hJ
    exact ⟨hU,hX,hY,hA,hH,hB,hJ⟩
  exfalso
  have h0 := row0 k U X Y A H B J t hk kl ku ht he hU hX hY hA hH hB hJ r0
  have h1 := row1 k U X Y A H B J t hk kl ku ht he hU hX hY hA hH hB hJ r1
  have h2 := row2 k U X Y A H B J t hk kl ku ht he hU hX hY hA hH hB hJ r2
  have h3 := row3 k U X Y A H B J t hk kl ku ht he hU hX hY hA hH hB hJ r3
  have h4 := row4 k U X Y A H B J t hk kl ku ht he hU hX hY hA hH hB hJ r4
  have h5 := row5 k U X Y A H B J t hk kl ku ht he hU hX hY hA hH hB hJ r5
  have h6 := row6 k U X Y A H B J t hk kl ku ht he hU hX hY hA hH hB hJ r6
  have h7 := row7 k U X Y A H B J t hk kl ku ht he hU hX hY hA hH hB hJ
  have h8 := row8 k U X Y A H B J t hk kl ku ht he hU hX hY hA hH hB hJ
  have h9 := row9 k U X Y A H B J t hk kl ku ht he hU hX hY hA hH hB hJ
  have h10 := row10 k U X Y A H B J t hk kl ku ht he hU hX hY hA hH hB hJ
  rcases r7 with g7|g8 <;> rcases r9 with g9|g10
  · exact finish7_9 U X Y A H B J t e hm.symm h0 h1 h2 h3 h4 h5 h6 (h7 g7) (h9 g9)
  · exact finish7_10 U X Y A H B J t e hm.symm h0 h1 h2 h3 h4 h5 h6 (h7 g7) (h10 g10)
  · exact finish8_9 U X Y A H B J t e hm.symm h0 h1 h2 h3 h4 h5 h6 (h8 g8) (h9 g9)
  · exact finish8_10 U X Y A H B J t e hm.symm h0 h1 h2 h3 h4 h5 h6 (h8 g8) (h10 g10)
