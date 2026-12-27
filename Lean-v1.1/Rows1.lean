import Geometry
noncomputable section
namespace Golden.Rigid.G1
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
lemma tame {x y t : ℝ} (a : |x| ≤ t) (b : |y| ≤ 1) : |x*y| ≤ t := by
  rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) b).trans a
lemma first {x y t : ℝ} (a : |x| ≤ t) (b : |y| ≤ 1/50000) : |x*y| ≤ t/50000 := by
  rw [abs_mul]; linarith only [mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)]
lemma second {x y t : ℝ} (a : |x| ≤ t) (b : |y| ≤ t) (c : t ≤ 1/8000) : |x*y| ≤ t/8000 := by
  rw [abs_mul]; linarith only [mul_le_mul a (b.trans c) (abs_nonneg _) ((abs_nonneg _).trans a)]
theorem row7 (k U X Y A H B J t : ℝ) (hk : k^2+k = 1) (kl : 618033/1000000 ≤ k) (ku : k ≤ 618035/1000000) (ht : 0 ≤ t) (he : t ≤ 1/8000) (hU : |U| ≤ t) (hX : |X| ≤ t) (hY : |Y| ≤ t) (hA : |A| ≤ t) (hH : |H| ≤ t) (hB : |B| ≤ t) (hJ : |J| ≤ t) :
  let u := (2-k)/4+U
  let a : P := (1/2+A,-k+H)
  let b : P := ((1+k)/2+B,1+J)
  let c : P := ((1-k)/2+X,1+Y)
  area (0,0) a b ^ 2 - d u a b ≤ 0 → (-654508506289/250000000000 * U + 654508506289/250000000000 * A + -125000008232407913/250000000000000000 * H + 77254251943407913/125000000000000000 * B + -29508493711/250000000000 * J) ≤ t/20 := by
  intro u a b c h
  have hk1 : |k| ≤ 1 := by rw [abs_le];constructor <;> linarith only [kl,ku]
  have ht1 : t ≤ 1 := by linarith only [he]
  have hk2 : k^3 + k^2 = k := by linear_combination k*hk
  have hk3 : k^4 + k^3 = k^2 := by linear_combination k^2*hk
  dsimp [u,a,b,c,d,area] at h
  linear_combination h +
    (-1/4) * hk3 +
    (-1/2) * hk2 +
    (-1/4) * hk +
    (1) * (abs_le.mp (tame (tame (second hA hA he) (hJ.trans ht1)) (hJ.trans ht1))).1 +
    (2) * (abs_le.mp (tame (second hA hA he) (hJ.trans ht1))).1 +
    (1) * (abs_le.mp (tame (second hA hJ he) (hJ.trans ht1))).1 +
    (2) * (abs_le.mp (second hA hJ he)).1 +
    (1) * (abs_le.mp (tame (tame (second hA hJ he) hk1) hk1)).1 +
    (1) * (abs_le.mp (tame (tame (second hA hH he) (hJ.trans ht1)) hk1)).2 +
    (1) * (abs_le.mp (tame (second hA hJ he) hk1)).1 +
    (1) * (abs_le.mp (tame (second hA hH he) (hJ.trans ht1))).2 +
    (2) * (abs_le.mp (tame (tame (second hA hB he) (hJ.trans ht1)) hk1)).1 +
    (2) * (abs_le.mp (tame (tame (second hA hB he) (hH.trans ht1)) (hJ.trans ht1))).2 +
    (1) * (abs_le.mp (first hA (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^2-(95491506289/250000000000)| ≤ (1:ℝ)/50000))).1 +
    (1) * (abs_le.mp (tame (second hA hH he) hk1)).2 +
    (2) * (abs_le.mp (first hA (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^1-(309017/500000)| ≤ (1:ℝ)/50000))).1 +
    (1) * (abs_le.mp (second hA hH he)).2 +
    (2) * (abs_le.mp (tame (second hA hB he) hk1)).1 +
    (2) * (abs_le.mp (tame (second hA hB he) (hH.trans ht1))).2 +
    (2) * (abs_le.mp (second hA hB he)).1 +
    (1/4) * (abs_le.mp (second hJ hJ he)).2 +
    (1) * (abs_le.mp (first hJ (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^2-(95491506289/250000000000)| ≤ (1:ℝ)/50000))).1 +
    (1) * (abs_le.mp (tame (second hH hJ he) hk1)).2 +
    (1/2) * (abs_le.mp (second hH hJ he)).1 +
    (1) * (abs_le.mp (tame (second hB hJ he) hk1)).1 +
    (1) * (abs_le.mp (tame (second hB hH he) (hJ.trans ht1))).2 +
    (1/2) * (abs_le.mp (first hH (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^1-(309017/500000)| ≤ (1:ℝ)/50000))).2 +
    (1) * (abs_le.mp (second hB hH he)).2 +
    (1/2) * (abs_le.mp (first hH (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^3-(29508498798907913/125000000000000000)| ≤ (1:ℝ)/50000))).2 +
    (3/2) * (abs_le.mp (first hH (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^2-(95491506289/250000000000)| ≤ (1:ℝ)/50000))).2 +
    (1) * (abs_le.mp (first hB (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^3-(29508498798907913/125000000000000000)| ≤ (1:ℝ)/50000))).1 +
    (2) * (abs_le.mp (tame (tame (second hB hH he) hk1) hk1)).2 +
    (1) * (abs_le.mp (first hB (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^2-(95491506289/250000000000)| ≤ (1:ℝ)/50000))).1 +
    (1/4) * (abs_le.mp (tame (tame (second hH hH he) hk1) hk1)).1 +
    (3/4) * (abs_le.mp (tame (second hH hH he) hk1)).1 +
    (1) * (abs_le.mp (tame (tame (second hB hH he) (hH.trans ht1)) hk1)).1 +
    (2) * (abs_le.mp (tame (second hB hH he) hk1)).2 +
    (1/4) * (abs_le.mp (second hH hH he)).2 +
    (1) * (abs_le.mp (tame (second hB hH he) (hH.trans ht1))).1 +
    (1) * (abs_le.mp (tame (tame (second hB hB he) hk1) hk1)).1 +
    (2) * (abs_le.mp (tame (tame (second hB hB he) (hH.trans ht1)) hk1)).2 +
    (1) * (abs_le.mp (tame (tame (second hB hB he) (hH.trans ht1)) (hH.trans ht1))).1 +
    (1) * (abs_le.mp (second hB hB he)).2 +
    (1/4) * (abs_le.mp (tame (second hJ hJ he) hk1)).1 +
    (1) * (abs_le.mp (first hU (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^2-(95491506289/250000000000)| ≤ (1:ℝ)/50000))).2 +
    (2) * (abs_le.mp (tame (second hH hU he) hk1)).1 +
    (2) * (abs_le.mp (tame (second hJ hU he) hk1)).2 +
    (2) * (abs_le.mp (first hU (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^1-(309017/500000)| ≤ (1:ℝ)/50000))).2 +
    (1) * (abs_le.mp (tame (second hH hH he) (hU.trans ht1))).2 +
    (2) * (abs_le.mp (tame (second hH hJ he) (hU.trans ht1))).1 +
    (2) * (abs_le.mp (second hH hU he)).1 +
    (1) * (abs_le.mp (tame (second hJ hJ he) (hU.trans ht1))).2 +
    (2) * (abs_le.mp (second hJ hU he)).2 +
    (34691/800000) * ht

theorem row8 (k U X Y A H B J t : ℝ) (hk : k^2+k = 1) (kl : 618033/1000000 ≤ k) (ku : k ≤ 618035/1000000) (ht : 0 ≤ t) (he : t ≤ 1/8000) (hU : |U| ≤ t) (hX : |X| ≤ t) (hY : |Y| ≤ t) (hA : |A| ≤ t) (hH : |H| ≤ t) (hB : |B| ≤ t) (hJ : |J| ≤ t) :
  let u := (2-k)/4+U
  let a : P := (1/2+A,-k+H)
  let b : P := ((1+k)/2+B,1+J)
  let c : P := ((1-k)/2+X,1+Y)
  area (0,0) a b ^ 2 - d u b (0,0) ≤ 0 → (-1 * U + 500000006289/250000000000 * A + -404508505087907913/250000000000000000 * H + -47745748056592087/125000000000000000 * B + 154508506289/500000000000 * J) ≤ t/20 := by
  intro u a b c h
  have hk1 : |k| ≤ 1 := by rw [abs_le];constructor <;> linarith only [kl,ku]
  have ht1 : t ≤ 1 := by linarith only [he]
  have hk2 : k^3 + k^2 = k := by linear_combination k*hk
  have hk3 : k^4 + k^3 = k^2 := by linear_combination k^2*hk
  dsimp [u,a,b,c,d,area] at h
  linear_combination h +
    (-1/4) * hk3 +
    (-1/4) * hk2 +
    (-1/2) * hk +
    (1) * (abs_le.mp (tame (tame (second hA hA he) (hJ.trans ht1)) (hJ.trans ht1))).1 +
    (2) * (abs_le.mp (tame (second hA hA he) (hJ.trans ht1))).1 +
    (1) * (abs_le.mp (tame (second hA hJ he) (hJ.trans ht1))).1 +
    (2) * (abs_le.mp (second hA hJ he)).1 +
    (1) * (abs_le.mp (tame (tame (second hA hJ he) hk1) hk1)).1 +
    (1) * (abs_le.mp (tame (tame (second hA hH he) (hJ.trans ht1)) hk1)).2 +
    (1) * (abs_le.mp (tame (second hA hJ he) hk1)).1 +
    (1) * (abs_le.mp (tame (second hA hH he) (hJ.trans ht1))).2 +
    (2) * (abs_le.mp (tame (tame (second hA hB he) (hJ.trans ht1)) hk1)).1 +
    (2) * (abs_le.mp (tame (tame (second hA hB he) (hH.trans ht1)) (hJ.trans ht1))).2 +
    (1) * (abs_le.mp (second hA hA he)).1 +
    (1) * (abs_le.mp (first hA (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^2-(95491506289/250000000000)| ≤ (1:ℝ)/50000))).1 +
    (1) * (abs_le.mp (tame (second hA hH he) hk1)).2 +
    (1) * (abs_le.mp (first hA (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^1-(309017/500000)| ≤ (1:ℝ)/50000))).1 +
    (1) * (abs_le.mp (second hA hH he)).2 +
    (2) * (abs_le.mp (tame (second hA hB he) hk1)).1 +
    (2) * (abs_le.mp (tame (second hA hB he) (hH.trans ht1))).2 +
    (1/4) * (abs_le.mp (second hJ hJ he)).2 +
    (1/2) * (abs_le.mp (first hJ (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^2-(95491506289/250000000000)| ≤ (1:ℝ)/50000))).1 +
    (1/2) * (abs_le.mp (tame (second hH hJ he) hk1)).2 +
    (1) * (abs_le.mp (first hJ (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^1-(309017/500000)| ≤ (1:ℝ)/50000))).1 +
    (1/2) * (abs_le.mp (second hH hJ he)).2 +
    (1) * (abs_le.mp (tame (second hB hJ he) hk1)).1 +
    (1) * (abs_le.mp (tame (second hB hH he) (hJ.trans ht1))).2 +
    (1) * (abs_le.mp (first hH (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^1-(309017/500000)| ≤ (1:ℝ)/50000))).2 +
    (1) * (abs_le.mp (second hB hH he)).2 +
    (1/2) * (abs_le.mp (first hH (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^3-(29508498798907913/125000000000000000)| ≤ (1:ℝ)/50000))).2 +
    (1) * (abs_le.mp (first hH (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^2-(95491506289/250000000000)| ≤ (1:ℝ)/50000))).2 +
    (1) * (abs_le.mp (first hB (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^3-(29508498798907913/125000000000000000)| ≤ (1:ℝ)/50000))).1 +
    (2) * (abs_le.mp (tame (tame (second hB hH he) hk1) hk1)).2 +
    (1) * (abs_le.mp (first hB (by rw [abs_le];constructor <;> linarith only [hk,hk2,hk3,kl,ku] : |k^2-(95491506289/250000000000)| ≤ (1:ℝ)/50000))).1 +
    (1/4) * (abs_le.mp (tame (tame (second hH hH he) hk1) hk1)).1 +
    (1/2) * (abs_le.mp (tame (second hH hH he) hk1)).1 +
    (1) * (abs_le.mp (tame (tame (second hB hH he) (hH.trans ht1)) hk1)).1 +
    (2) * (abs_le.mp (tame (second hB hH he) hk1)).2 +
    (1/4) * (abs_le.mp (second hH hH he)).1 +
    (1) * (abs_le.mp (tame (second hB hH he) (hH.trans ht1))).1 +
    (1) * (abs_le.mp (tame (tame (second hB hB he) hk1) hk1)).1 +
    (2) * (abs_le.mp (tame (tame (second hB hB he) (hH.trans ht1)) hk1)).2 +
    (1) * (abs_le.mp (tame (tame (second hB hB he) (hH.trans ht1)) (hH.trans ht1))).1 +
    (1) * (abs_le.mp (second hB hB he)).2 +
    (1/4) * (abs_le.mp (tame (second hJ hJ he) hk1)).1 +
    (1) * (abs_le.mp (tame (second hJ hJ he) (hU.trans ht1))).2 +
    (2) * (abs_le.mp (second hJ hU he)).2 +
    (17911/400000) * ht
