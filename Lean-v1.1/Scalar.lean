import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Max

noncomputable section
namespace Golden

theorem sqdiff (a b : ℝ) : 2*a*b ≤ a^2+b^2 := by nlinarith [sq_nonneg (a - b)]

theorem lagrange (x y a b : ℝ) (h : a^2+b^2=1) : (a*x+b*y)^2 ≤ x^2+y^2 := by
  have h1 : (x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) - (a * x + b * y) ^ 2 = (a * y - b * x) ^ 2 := by ring
  rw [h, mul_one] at h1
  linarith [sq_nonneg (a * y - b * x)]


theorem between (x y z d : ℝ) (hx : x ≤ y) (hy : y ≤ z) (hd : z-x ≤ d) (h : 0 ≤ d) : |y-(x+z)/2| ≤ d/2 := by
  rw [abs_le]
  constructor <;> linarith


theorem cross (x y z t u v : ℝ) : (y-x)*(v-u)-(z-x)*(t-u) = (y-x)*v+(z-y)*u+(x-z)*t := by ring


theorem bound (x y a b d : ℝ) (h : x^2+y^2 ≤ d^2) (g : a^2+b^2 ≤ d^2) (d0 : 0 ≤ d) : (x-a)^2+(y-b)^2 ≤ (2*d)^2 := by
  calc
    (x - a) ^ 2 + (y - b) ^ 2
        ≤ (x - a) ^ 2 + (y - b) ^ 2 + ((x + a) ^ 2 + (y + b) ^ 2) := by
          linarith [sq_nonneg (x + a), sq_nonneg (y + b)]
    _ = 2 * (x ^ 2 + y ^ 2) + 2 * (a ^ 2 + b ^ 2) := by ring
    _ ≤ 2 * d ^ 2 + 2 * d ^ 2 := by linarith
    _ = (2 * d) ^ 2 := by ring


theorem interpolate (a b t s d : ℝ) (ha : |a| ≤ d) (hb : |b| ≤ d) (ht : 0 ≤ t) (hs : 0 ≤ s) (h : s+t ≤ 1) : |s*a+t*b| ≤ d := by
  rw [abs_le] at ha hb ⊢
  have h1 : -(s * d) ≤ s * a := by
    simpa only [mul_neg] using mul_le_mul_of_nonneg_left ha.1 hs
  have h2 : s * a ≤ s * d := mul_le_mul_of_nonneg_left ha.2 hs
  have h3 : -(t * d) ≤ t * b := by
    simpa only [mul_neg] using mul_le_mul_of_nonneg_left hb.1 ht
  have h4 : t * b ≤ t * d := mul_le_mul_of_nonneg_left hb.2 ht
  have hd : 0 ≤ d := by linarith [ha.1, ha.2]
  have h5 : s * d + t * d ≤ d := by
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h hd
  constructor <;> linarith

