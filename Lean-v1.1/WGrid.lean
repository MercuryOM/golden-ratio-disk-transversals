import Grid
namespace Golden.Sep
open Cert
def closeW (u : ℤ) (p q : R) : Bool :=
  decide (25*ds u (span p.l p.r q.l q.r) (span p.b p.t q.b q.t) < 9*u*S*S)
def rejectW (z : Box) (q : R) (i j : ℕ) : Bool :=
  if i == 5 then decide (0 ≤ z.u) && closeW z.u (z.atP j) q
  else if i == 6 then far z.u (z.atP j) q
  else tri z.v (z.atP i) (z.atP j) q
def badW (z : Box) (n : Band) (k i j : ℕ) : Bool :=
  if k == 6 then decide (z.b.high n.x n.y ≤ n.a)
  else if k == 5 then decide (z.c.t - z.f.b < M) || decide (z.c.t < -z.f.t) ||
    decide (z.c.t < z.b.b) || decide (z.b.t < z.f.b)
  else (i != 5 || (k < 5 && j < 5 && k != j && (z.five || (k < 4 && j < 4)))) &&
    rejectW z (z.atP k) i j
def left (p q r : R) : Bool :=
  p.all fun x y => q.all fun a b =>
    decide (r.high (b-y) (x-a) ≤ (b-y)*x-(a-x)*y)
def cycle5 (a b c d e r : R) : Bool :=
  left a b r && left b c r && left c d r && left d e r && left e a r
inductive Scan where
 | no (i j : ℕ)
 | split (y : Bool) (m : ℤ) (l r : Scan)
 | yes
 | inside (t : Bool)
def seeW (z : Box) (p : R → Bool) (q : R) : Scan → Bool
 | .no i j => rejectW z q i j
 | .split y m l r => seeW z p (q.cut y m false) l && seeW z p (q.cut y m true) r
 | .yes => p q
 | .inside t => if t then cycle5 O z.f E z.b z.c q else cycle5 O z.b z.f E z.c q
inductive WTree where
 | no (k i j : ℕ)
 | split (i : ℕ) (y : Bool) (m : ℤ) (l r : WTree)
 | force (n : Band) (b : R) (a : Scan) (t : WTree)
 | seal (a : Scan) (t : WTree)
 | strip (n : Band) (a : Scan)
 | side (i j : ℕ) (v w f : ℤ)
 | done
def checkW (z : Box) (g : Band) (closed : Bool) : WTree → Bool
 | .no k i j => badW z g k i j
 | .split i y m l r => checkW (z.cut i y m false) g closed l && checkW (z.cut i y m true) g closed r
 | .force n b a t => !z.five && narrow z n &&
    seeW z (fun q => decide (q.high (-n.x) (-n.y) ≤ n.b) &&
      (decide (q.high n.x n.y ≤ n.a) || q.sub b)) z.world a &&
    checkW {z with b := b, five := true} {n with b := 0} false t
 | .seal a t => seeW z (fun _ => false) z.world a && checkW z g true t
 | .strip n a => narrow z n && (closed || seeW z n.inside z.world a)
 | .side i j v w f => closed && decide (0 ≤ z.u) && thin z i j v w f
 | .done => closed && small z
end Golden.Sep
