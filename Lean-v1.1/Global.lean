import Edge
import Cert0
import Cert1
import Cert2
import Cert3
import Cert4
import Cert5
import Cert6
import Cert7
import Cert8
import Cert9
import Cert10
import Cert11
import Cert12
noncomputable section
namespace Golden.Cert
def initial (i : ℕ) : Box :=
  ⟨(i:ℤ)*32768,((i:ℤ)+1)*32768,⟨0,524288,848315,1048576⟩,⟨0,1048576,(-1048576),(-648055)⟩,O,false⟩
lemma root_accept (i : ℕ) (hi : i ≤ 12) : ∃ t, check (initial i) t = true := by
  interval_cases i
  · exact ⟨_,C0.ok⟩
  · exact ⟨_,C1.ok⟩
  · exact ⟨_,C2.ok⟩
  · exact ⟨_,C3.ok⟩
  · exact ⟨_,C4.ok⟩
  · exact ⟨_,C5.ok⟩
  · exact ⟨_,C6.ok⟩
  · exact ⟨_,C7.ok⟩
  · exact ⟨_,C8.ok⟩
  · exact ⟨_,C9.ok⟩
  · exact ⟨_,C10.ok⟩
  · exact ⟨_,C11.ok⟩
  · exact ⟨_,C12.ok⟩

theorem global (g : Config) (hu : g.u ≤ 39/100) (c f : P)
    (ho : (0,0) ∈ g.X) (he : ((S:ℝ),0) ∈ g.X) (hc : c ∈ g.X) (hf : f ∈ g.X)
    (ext : ∀ p ∈ g.X, 0 ≤ p.1 ∧ p.1 ≤ S ∧ f.2 ≤ p.2 ∧ p.2 ≤ c.2)
    (a : -f.2 ≤ c.2) (x : c.1 ≤ (S:ℝ)/2) (y : c.2 ≤ S) : Near g := by
  obtain ⟨p,hp,q,hq,w⟩ := g.wide 0 1 (by norm_num)
  simp [dot] at w
  have h1 := (ext p hp).2.2.2
  have h2 := (ext q hq).2.2.1
  have h3 := ext c hc
  have h4 := ext f hf
  have t : (M:ℝ) ≤ c.2 - f.2 := by linarith
  have gp := g.pos
  have ex : ∃ i : ℕ, i ≤ 12 ∧ ((i:ℤ)*32768:ℤ) ≤ S*g.u ∧
      S*g.u ≤ (((i:ℤ)+1)*32768:ℤ) := by
    by_cases h10 : (S:ℝ)*g.u ≤ 32768
    · exact ⟨0,by decide,by norm_num [S] at * <;> linarith,by norm_num [S] at * <;> linarith⟩
    by_cases h11 : (S:ℝ)*g.u ≤ 65536
    · exact ⟨1,by decide,by norm_num [S] at * <;> linarith,by norm_num [S] at * <;> linarith⟩
    by_cases h12 : (S:ℝ)*g.u ≤ 98304
    · exact ⟨2,by decide,by norm_num [S] at * <;> linarith,by norm_num [S] at * <;> linarith⟩
    by_cases h13 : (S:ℝ)*g.u ≤ 131072
    · exact ⟨3,by decide,by norm_num [S] at * <;> linarith,by norm_num [S] at * <;> linarith⟩
    by_cases h14 : (S:ℝ)*g.u ≤ 163840
    · exact ⟨4,by decide,by norm_num [S] at * <;> linarith,by norm_num [S] at * <;> linarith⟩
    by_cases h15 : (S:ℝ)*g.u ≤ 196608
    · exact ⟨5,by decide,by norm_num [S] at * <;> linarith,by norm_num [S] at * <;> linarith⟩
    by_cases h16 : (S:ℝ)*g.u ≤ 229376
    · exact ⟨6,by decide,by norm_num [S] at * <;> linarith,by norm_num [S] at * <;> linarith⟩
    by_cases h17 : (S:ℝ)*g.u ≤ 262144
    · exact ⟨7,by decide,by norm_num [S] at * <;> linarith,by norm_num [S] at * <;> linarith⟩
    by_cases h18 : (S:ℝ)*g.u ≤ 294912
    · exact ⟨8,by decide,by norm_num [S] at * <;> linarith,by norm_num [S] at * <;> linarith⟩
    by_cases h19 : (S:ℝ)*g.u ≤ 327680
    · exact ⟨9,by decide,by norm_num [S] at * <;> linarith,by norm_num [S] at * <;> linarith⟩
    by_cases h20 : (S:ℝ)*g.u ≤ 360448
    · exact ⟨10,by decide,by norm_num [S] at * <;> linarith,by norm_num [S] at * <;> linarith⟩
    by_cases h21 : (S:ℝ)*g.u ≤ 393216
    · exact ⟨11,by decide,by norm_num [S] at * <;> linarith,by norm_num [S] at * <;> linarith⟩
    by_cases h22 : (S:ℝ)*g.u ≤ 425984
    · exact ⟨12,by decide,by norm_num [S] at * <;> linarith,by norm_num [S] at * <;> linarith⟩

    norm_num [S] at *;linarith
  obtain ⟨i,hi,hlo,hhi⟩ := ex
  obtain ⟨tree,ht⟩ := root_accept i hi
  have cn : 0 < c.2 := by linarith [mpos]
  have fn : f.2 < 0 := by norm_num [M,S] at y t;linarith
  apply check_ok (g:=g) (c:=c) (f:=f) (b:=(0,0)) _ ht
  refine ⟨hlo,hhi,?_,?_,by simp [initial,R.mem,O],ho,he,hc,hf,ho,ext,a,t,?_⟩
  · simp [initial,R.mem];norm_num [S,M] at *;exact ⟨h3.1,by linarith,by linarith,y⟩
  · simp [initial,R.mem];norm_num [S,M] at *;exact ⟨h4.1,h4.2.1,by linarith,by linarith⟩
  · intro i j hi hj ne r
    simp [initial] at r
    have h5 := r.1
    have h6 := r.2
    interval_cases i <;> interval_cases j <;> simp [S,Prod.ext_iff] at * <;> grind
#print axioms global

