import Delays
namespace Sigma.Design
open Poly Family
def j (i : Nat) := if i=4 then a+2 else a+1
def k (i : Nat) := L i+1-j i
def b4 (i : Nat) := four (j i) (k i) (L i)
def norm (i : Nat) := (b4 i).c+(b4 i).p+(b4 i).u+(b4 i).v
def moment4 (i d : Nat) :=
  let pow := fun arg : Expr => Nat.rec (motive:=fun _ => Expr) 1 (fun _ z => z*arg) d
  (b4 i).c-(b4 i).p*pow (j i)+(b4 i).u*pow (k i)-(b4 i).v*pow (L i)
def baseChecks (i : Nat) : Prop :=
  check ((b4 i).den)=true ∧ check ((b4 i).c-(b4 i).den)=true ∧
  check ((b4 i).p)=true ∧ check ((b4 i).u)=true ∧ check ((b4 i).v)=true ∧
  check (4*(b4 i).den-3*norm i)=true ∧ check (B i)=true ∧
  eq (norm i*B i) ((b4 i).den*M i)=true ∧
  eq (moment4 i 0) (b4 i).den=true ∧ eq (moment4 i 1) 0=true ∧
  eq (moment4 i 2) 0=true ∧ eq (moment4 i 3) 0=true

set_option maxHeartbeats 2000000 in
theorem baseTable {i : Nat} (hi : i≤4) : baseChecks i := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    unfold baseChecks <;> decide +kernel

def fourTaps (i : Nat) (x : Int) : Filter :=
  ⟨val x (j i),val x (k i),val x (L i),val x (b4 i).c,val x (b4 i).p,
    0,val x (b4 i).u,val x (b4 i).v⟩

variable {i : Nat} {x : Int}
theorem fourOrder (hi : i≤4) (x : Int) :
    Order (fourTaps i x) (val x (b4 i).den) := by
  obtain ⟨_,_,_,_,_,_,_,_,z0,z1,z2,z3⟩ := baseTable hi
  have m0 := equal z0 x
  have m1 := equal z1 x
  have m2 := equal z2 x
  have m3 := equal z3 x
  have nv : val x 0 = 0 := rfl
  have pow (arg : Expr) (n : Nat) :
      val x (Nat.rec (motive:=fun _ => Expr) 1 (fun _ z => z*arg) n) = (val x arg)^n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Int.pow_succ,← ih];rfl
  unfold Order
  simp only [moment4,pow,plus,minus,times,nv,one,fourTaps,Filter.w,Int.zero_sub,Int.neg_neg,
    Int.pow_succ,Int.pow_zero,Int.mul_one,Int.one_mul,Int.zero_mul,Int.sub_zero]
    at m0 m1 m2 m3 ⊢
  exact ⟨m0,m1,m2,m3⟩

structure NormBound (h : Filter) (d : Int) : Prop where
  pd : 0<d
  c : d<h.c
  p : 0<h.p
  s : h.s=0
  u : 0<h.u
  v : 0<h.v
  b : 1<h.b
  f : h.b<h.f
  l : h.f<h.L
  small : 3*h.H<4*d

theorem fourBounds (hi : i≤4) (hx : 0≤x) :
    NormBound (fourTaps i x) (val x (b4 i).den) ∧ 0<val x (B i) ∧
    (fourTaps i x).H*val x (B i)=val x (b4 i).den*val x (M i) := by
  obtain ⟨d,c,p,u,v,r,bp,e,_⟩ := baseTable hi
  have cv : val x (b4 i).den < val x (b4 i).c := by
    have z := checked c hx;rw [minus] at z;omega
  have h : (fourTaps i x).H = val x (norm i) := by
    simp only [fourTaps,Filter.H,norm,plus,Int.add_zero]
  have bound : 0<4*val x (b4 i).den-3*val x (norm i) := checked r hx
  have ij : 1<val x (j i) ∧ val x (j i)<val x (k i) ∧ val x (k i)<val x (L i) := by
    have two (z : Int) : val z 2=2 := rfl
    simp only [j,k,L,a,plus,minus,times,cval,xval,one,fourVal,twenty]
    split <;> simp only [plus,two,one,xval,twenty] <;> omega
  refine ⟨⟨checked d hx,cv,checked p hx,rfl,checked u hx,checked v hx,
    ij.1,ij.2.1,ij.2.2,by rw [h];omega⟩,checked bp hx,?_⟩
  rw [h];exact equal e x
#print axioms baseTable
#print axioms fourOrder
#print axioms fourBounds
end Sigma.Design
