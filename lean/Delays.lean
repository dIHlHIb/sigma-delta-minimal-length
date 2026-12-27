import Window
import Rational
namespace Sigma.Design
open Poly Family

def Order (h : Filter) (d : Int) :=
  h.w (fun _ => 1) 0=d ∧ h.w (fun j => -j) 0=0 ∧
  h.w (fun j => (-j)^2) 0=0 ∧ h.w (fun j => (-j)^3) 0=0

variable {x r : Int} {i : Nat}
theorem moments (hi : i≤3) (x r : Int) : Order (taps i x r) (common i x r) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,z0,z1,z2,z3⟩ := (tables hi).1
  have m0 := congrArg (fun z => z*r) (equal z0 x)
  have m1 := congrArg (fun z => z*r) (equal z1 x)
  have m2 := congrArg (fun z => z*r) (equal z2 x)
  have m3 := congrArg (fun z => z*r) (equal z3 x)
  have nv : val x 0 = 0 := rfl
  have pow (arg : Expr) (n : Nat) :
      val x (Nat.rec (motive:=fun _ => Expr) 1 (fun _ z => z*arg) n) = (val x arg)^n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Int.pow_succ,← ih];rfl
  simp only [moment,plus,minus,times,one,nv,pow] at m0 m1 m2 m3
  unfold Order
  simp only [taps,Filter.w,common,Int.zero_sub,Int.neg_neg,Int.neg_sub,Int.sub_neg,
    Int.pow_succ,Int.pow_zero,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero,
    Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_comm,
    Int.mul_left_comm,Int.mul_neg,Int.neg_mul] at m0 m1 m2 m3 ⊢
  omega

theorem peakBounds (hi : i≤3) (hx : 0≤x) : 0 < A i x ∧ A i x < D i x := by
  obtain ⟨_,_,_,_,_,_,n,_,_,m,_⟩ := (tables hi).1
  obtain ⟨pn,pd,_⟩ := (tables hi).2 (chooseSecond i x)
  have l : 0<(2*val x (W i)-val x (H i))*ratio i x := Int.mul_pos (checked n hx) (checked pd hx)
  have e : 0<bonus i x := checked pn hx
  refine ⟨by unfold A peak;omega,?_⟩
  obtain ⟨_,b,_,_,u⟩ := interval hi hx
  have z := checked m hx;rw [minus] at z
  have w := Int.mul_lt_mul_of_pos_right (show val x (B (i+1))<val x (M (i+1)) by omega)
    (valid hi hx).pd
  have := Int.lt_of_mul_lt_mul_left (Int.lt_trans w u) (Int.le_of_lt b)
  omega

def Result (l : Int) (i : Nat) (x : Int) : Prop :=
  i≤3 ∧ 0≤x ∧ l=4*(x+20)+i-1 ∧
  (filter i x).L=l ∧ 1<(filter i x).b ∧ (filter i x).b+1<(filter i x).f ∧
  Good (filter i x) (D i x) (A i x) ∧ 0<A i x ∧ A i x<D i x ∧
  Order (filter i x) (D i x) ∧ Interval i x ∧ RealSafe (D i x) (A i x) (filter i x).w

theorem design (hi : i≤3) (hx : 0≤x) : Result (4*(x+20)+(i:Int)-1) i x := by
  have g := valid hi hx
  obtain ⟨h1,h2,_,_,hl⟩ := indices hi hx
  obtain ⟨p,a⟩ := peakBounds hi hx
  exact ⟨hi,hx,rfl,hl,h1,h2,g,p,a,moments hi _ _,interval hi hx,realFamily g⟩

theorem everyDelay (l : Int) (hl : 79≤l) :
    Result l ((l+1)%4).toNat ((l+1)/4-20) := by
  have h := design (i:=((l+1)%4).toNat) (x:=(l+1)/4-20) (by omega) (by omega)
  rwa [show 4*((l+1)/4-20+20)+(((l+1)%4).toNat:Int)-1=l by omega] at h

theorem delay79 : Result 79 0 0 ∧ A 0 0*23750444315=D 0 0*18086351316 ∧
    val 0 (B 0)*188=(2*val 0 (B 0)-val 0 (M 0))*247 :=
  ⟨everyDelay 79 (by decide),by decide +kernel⟩
#print axioms moments
#print axioms design
#print axioms everyDelay
#print axioms delay79
end Sigma.Design
