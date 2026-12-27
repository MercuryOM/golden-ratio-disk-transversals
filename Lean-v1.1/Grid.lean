import Scalar
namespace Golden.Cert
def S : ℤ := 1048576
def M : ℤ := 1696631
structure R where
  l : ℤ
  r : ℤ
  b : ℤ
  t : ℤ
structure Box where
  u : ℤ
  v : ℤ
  c : R
  f : R
  b : R
  five : Bool
def O : R := ⟨0,0,0,0⟩
def E : R := ⟨S,S,0,0⟩
def Box.atP (z : Box) : ℕ → R
 | 0 => O
 | 1 => E
 | 2 => z.c
 | 3 => z.f
 | _ => z.b
def Box.world (z : Box) : R := ⟨0,S,z.f.b,z.c.t⟩
def R.cut (z : R) (y : Bool) (m : ℤ) (s : Bool) : R :=
  if y then if s then {z with b := m} else {z with t := m}
  else if s then {z with l := m} else {z with r := m}
def Box.cut (z : Box) (i : ℕ) (y : Bool) (m : ℤ) (s : Bool) : Box :=
  match i with
  | 0 => if s then {z with u := m} else {z with v := m}
  | 1 => {z with c := z.c.cut y m s}
  | 2 => {z with f := z.f.cut y m s}
  | _ => {z with b := z.b.cut y m s}
def R.all (z : R) (p : ℤ → ℤ → Bool) : Bool :=
  p z.l z.b && (z.b == z.t || p z.l z.t) &&
  (z.l == z.r || (p z.r z.b && (z.b == z.t || p z.r z.t)))
def sq (x : ℤ) := x*x
def ds (u x y : ℤ) := S*sq x + u*sq y
def det (x y a b c d : ℤ) := (a-x)*(d-y)-(c-x)*(b-y)
def tri (u : ℤ) (p q r : R) : Bool :=
  p.all fun x y => q.all fun a b => r.all fun c d =>
    let h := det x y a b c d
    let k := sq h
    decide (0 < h) && decide (S*ds u (x-a) (y-b) < k) &&
      decide (S*ds u (x-c) (y-d) < k) && decide (S*ds u (a-c) (b-d) < k)
def gap (a b c d : ℤ) := max 0 (max (a-d) (c-b))
def span (a b c d : ℤ) := max (d-a) (b-c)
def far (u : ℤ) (p q : R) : Bool :=
  decide (S*S*S < ds u (gap p.l p.r q.l q.r) (gap p.b p.t q.b q.t))
def close (u : ℤ) (p q : R) : Bool :=
  decide (ds u (span p.l p.r q.l q.r) (span p.b p.t q.b q.t) < u*S*S)
def reject (z : Box) (q : R) (i j : ℕ) : Bool :=
  if i == 5 then decide (0 ≤ z.u) && close z.u (z.atP j) q
  else if i == 6 then far z.u (z.atP j) q
  else tri z.v (z.atP i) (z.atP j) q
def bad (z : Box) (k i j : ℕ) : Bool :=
  if k == 5 then decide (z.c.t - z.f.b < M) || decide (z.c.t < -z.f.t) ||
    decide (z.c.t < z.b.b) || decide (z.b.t < z.f.b)
  else (i != 5 || (k < 5 && j < 5 && k != j && (z.five || (k < 4 && j < 4)))) &&
    reject z (z.atP k) i j
def R.high (p : R) (x y : ℤ) := x*(if x<0 then p.l else p.r) + y*(if y<0 then p.b else p.t)
def R.sub (p q : R) : Bool :=
  decide (q.l ≤ p.l) && decide (p.r ≤ q.r) && decide (q.b ≤ p.b) && decide (p.t ≤ q.t)
structure Band where
  x : ℤ
  y : ℤ
  a : ℤ
  b : ℤ
def Band.inside (n : Band) (p : R) : Bool :=
  decide (p.high n.x n.y ≤ n.a) && decide (p.high (-n.x) (-n.y) ≤ n.b)
def each (p : R → Bool) (z : Box) : Bool := p O && p E && p z.c && p z.f && p z.b
def narrow (z : Box) (n : Band) : Bool :=
  decide (S*sq (n.a+n.b) < sq M * ds z.u n.y n.x) && each n.inside z
inductive Cover where
 | no (i j : ℕ)
 | split (y : Bool) (m : ℤ) (l r : Cover)
 | yes
def see (z : Box) (p : R → Bool) (q : R) : Cover → Bool
 | .no i j => reject z q i j
 | .split y m l r => see z p (q.cut y m false) l && see z p (q.cut y m true) r
 | .yes => p q

def edge (u v w f : ℤ) (p q r : R) : Bool :=
  p.all fun x y => q.all fun a b =>
    let h := (S*v*(a-x)+u*w*(b-y))*M
    let k := (b-y)*x-(a-x)*y
    decide (r.high (b-y) (x-a) ≤ k) && decide ((r.high (y-b) (a-x)+k)*f*S < h)
def thin (z : Box) (i j : ℕ) (v w f : ℤ) : Bool :=
  let p := z.atP i
  let q := z.atP j
  let g := fun k => k == i || k == j || edge z.u v w f p q (z.atP k)
  decide (0 < f) && decide (ds z.u v w ≤ S*sq f) &&
    decide (i < 5) && decide (j < 5) && i != j &&
    g 0 && g 1 && g 2 && g 3 && g 4
def small (z : Box) : Bool :=
  decide (362150 ≤ z.u) && decide (z.v ≤ 362400) &&
  z.c.sub ⟨200130,200385,1048450,S⟩ &&
  z.f.sub ⟨524160,524416,-648185,-647928⟩ &&
  z.b.sub ⟨848190,848445,1048450,S⟩

inductive Tree where
 | no (k i j : ℕ)
 | split (i : ℕ) (y : Bool) (m : ℤ) (l r : Tree)
 | force (n : Band) (b : R) (a : Cover) (t : Tree)
 | strip (n : Band) (a : Cover)
 | side (i j : ℕ) (v w f : ℤ) (a : Cover)
 | done (a : Cover)
def check (z : Box) : Tree → Bool
 | .no k i j => bad z k i j
 | .split i y m l r => check (z.cut i y m false) l && check (z.cut i y m true) r
 | .force n b a t => !z.five && narrow z n &&
    see z (fun q => decide (q.high (-n.x) (-n.y) ≤ n.b) &&
      (decide (q.high n.x n.y ≤ n.a) || q.sub b)) z.world a &&
    check {z with b := b, five := true} t
 | .strip n a => narrow z n && see z n.inside z.world a
 | .side i j v w f a => decide (0 ≤ z.u) && thin z i j v w f && see z (fun _ => false) z.world a
 | .done a => small z && see z (fun _ => false) z.world a
end Golden.Cert



