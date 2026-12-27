import Poly
namespace Sigma.Design
open Poly
-- a = x+20. Residue i = k+1, 0 ≤ i ≤ 3.
def a : Expr := .x+20
def L (i : Nat) := 4*a + Expr.c i - 1
def b (i : Nat) := if i=3 then a+1 else a
def f (i : Nat) := if i=2 then 3*b i+1 else 3*b i

-- Positive magnitudes of Lagrange coefficients over the Vandermonde product.
structure Four where
  den : Expr
  c : Expr
  p : Expr
  u : Expr
  v : Expr

def four (j r l : Expr) : Four :=
  ⟨(j-1)*(r-1)*(l-1)*(r-j)*(l-j)*(l-r),
   j*r*l*(r-j)*(l-j)*(l-r),
   r*l*(r-1)*(l-1)*(l-r),
   j*l*(j-1)*(l-1)*(l-j),
   j*r*(j-1)*(r-1)*(r-j)⟩
def left (i) := four (b i) (f i) (L i)
def right (i) := four (b i+1) (f i) (L i)
def W (i) := 5*(left i).den*(right i).den
def mix (i) (y z : Expr) := 3*(right i).den*y + 2*(left i).den*z
def C (i) := mix i (left i).c (right i).c
def P (i) := 3*(right i).den*(left i).p
def S (i) := 2*(left i).den*(right i).p
def U (i) := mix i (left i).u (right i).u
def V (i) := mix i (left i).v (right i).v
def H (i) := C i+P i+S i+U i+V i
def T (i) := if i=2 then S i else P i
-- P(0) of the paper. i=4 handles the successor of residue 3.
def t (i) := L i+1-2*(if i=4 then a+2 else a+1)
def M (i) :=
  let n := L i-1
  let z := n+2
  z*z*z-(n*n-n*t i+t i*t i)*z
def B (i) := (L i-1)*t i*(L i-1-t i)
def cube := 4*a*a*a
-- Candidate increments over W*den.
def num (i : Nat) (y : Bool) :=
  if y then 2*P i*P i*T i*U i else 2*S i*P i*(C i-W i)
def den (i : Nat) (y : Bool) :=
  if y then (P i*P i+P i*W i+W i*W i)*U i+P i*P i*T i
  else C i*(P i+W i)+S i*P i
def adjusted (i y) := H i*den i y-num i y
def lower (i : Nat) (y : Bool) :=
  cube*(M i*W i*den i y-B i*adjusted i y)-B i*W i*den i y
def upper (i : Nat) (y : Bool) :=
  B (i+1)*adjusted i y-M (i+1)*W i*den i y
def moment (i) (d : Nat) :=
  let pow := fun arg : Expr => Nat.rec (motive:=fun _ => Expr) 1 (fun _ z => z*arg) d
  C i-P i*pow (b i)-S i*pow (b i+1)+U i*pow (f i)-V i*pow (L i)

def basics (i : Nat) : Prop :=
  check (W i)=true ∧ check (C i-W i)=true ∧ check (P i)=true ∧
  check (S i)=true ∧ check (U i)=true ∧ check (V i)=true ∧
  check (2*W i-H i)=true ∧ check (B i)=true ∧ check (B (i+1))=true ∧
  check (M (i+1)-B (i+1))=true ∧
  eq (moment i 0) (W i)=true ∧ eq (moment i 1) 0=true ∧
  eq (moment i 2) 0=true ∧ eq (moment i 3) 0=true

def window (i : Nat) (y : Bool) : Prop :=
  check (num i y)=true ∧ check (den i y)=true ∧
  check (lower i y)=true ∧ check (upper i y)=true
end Sigma.Design
