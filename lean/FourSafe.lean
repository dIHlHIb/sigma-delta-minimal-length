import Benchmark
import Witness
namespace Sigma.Design
open Poly Family
variable {h : Filter} {d : Int}

theorem normPeak (g : NormBound h d) : 0 < 2*d-h.H ∧ 2*d-h.H < d := by
  have b := g.small;have := g.pd
  have gt : d<h.H := by
    have := g.c;have := g.p;have := g.s;have := g.u;have := g.v;unfold Filter.H;omega
  omega

theorem weighted {t a b : Int} (pos : 0<a) (z : -t≤b ∧ b≤t) :
    -(a*t)≤a*b ∧ a*b≤a*t := by
  have u := Int.mul_le_mul_of_nonneg_left z.2 (Int.le_of_lt pos)
  have l := Int.mul_le_mul_of_nonneg_left z.1 (Int.le_of_lt pos)
  rw [Int.mul_neg] at l;omega

theorem normControl (g : NormBound h d) : Controlled d h.w := by
  intro a b r j hr e
  have part (k i : Int) (hk : 0<k) :
      r*(k*a i)-r*k ≤ k*b i ∧ k*b i ≤ r*(k*a i)+r*k := by
    have u := Int.mul_le_mul_of_nonneg_left (e i).2 (Int.le_of_lt hk)
    have l := Int.mul_le_mul_of_nonneg_left (e i).1 (Int.le_of_lt hk)
    rw [Int.mul_add,Int.mul_left_comm k r,Int.mul_comm k r] at u
    rw [Int.mul_sub,Int.mul_left_comm k r,Int.mul_comm k r] at l
    exact ⟨l,u⟩
  have x := part h.c (j-1) (Int.lt_trans g.pd g.c)
  have y := part h.p (j-h.b) g.p
  have m := part h.u (j-h.f) g.u
  have n := part h.v (j-h.L) g.v
  have bound := Int.mul_le_mul_of_nonneg_left
    (show h.H≤2*d by have := normPeak g;omega) (Int.le_of_lt hr)
  simp only [Filter.H,g.s,Int.mul_add,Int.mul_zero] at bound
  simp only [Filter.w,g.s,Int.zero_mul,Int.mul_add,Int.mul_sub,Int.mul_zero];omega

theorem fourSafe (g : NormBound h d) : RealSafe d (2*d-h.H) h.w := by
  apply transfer g.pd (normControl g)
  apply safe g.pd (Int.le_of_lt (normPeak g).1) (neg h)
  · intro x j pre
    have := g.b;have := g.f;have := g.l
    unfold Filter.w
    rw [pre _ (show j-1<j by omega),pre (j-h.b) (by omega),pre (j-h.b-1) (by omega),
      pre (j-h.f) (by omega),pre (j-h.L) (by omega)]
    simp
  intro m v n hm hist step _
  have pd := g.pd;have pa := (normPeak g).1;have := g.b;have := g.f;have := g.l
  have w : h.w v n ≤ h.H*(m+1) := by
    have bound (i : Int) (hi : i<n) : -(m+1) ≤ v i ∧ v i ≤ m+1 := by
      have := hist i hi;omega
    have c := weighted (Int.lt_trans g.pd g.c) (bound (n-1) (by omega))
    have p := weighted g.p (bound (n-h.b) (by omega))
    have u := weighted g.u (bound (n-h.f) (by omega))
    have l := weighted g.v (bound (n-h.L) (by omega))
    simp only [Filter.w,Filter.H,g.s,Int.add_mul,Int.zero_mul];omega
  rcases step n with a|a
  · apply Int.le_of_mul_le_mul_left _ pd
    rw [Int.mul_add,Int.mul_comm d 100000000000]
    rw [Int.sub_mul,Int.mul_assoc] at a
    rw [Int.mul_add,Int.mul_one] at w;omega
  have := a.1;omega

theorem fourWitness (g : NormBound h d) :
    Exact d (2*d-h.H) h.w (drive d h.w g.pd) half bits := by
  apply Sigma.running
  · intro x j r;unfold Filter.w
    simp only [Int.add_mul,Int.sub_mul,Int.mul_assoc]
  intro j hj
  have lead : -h.c ≤ d*z j+h.c*z (j-1) ∧ d*z j+h.c*z (j-1) ≤ h.c := by
    have := g.pd;have := g.c
    unfold z
    repeat' first | split | (simp only [Int.mul_zero,Int.mul_neg,Int.mul_one];omega)
  have p := weighted (t:=1) g.p (zRange (j-h.b))
  have u := weighted (t:=1) g.u (zRange (j-h.f))
  have v := weighted (t:=1) g.v (zRange (j-h.L))
  have s := g.small
  simp only [Filter.H,Filter.w,g.s,Int.zero_mul,Int.mul_one,Int.neg_mul] at p u v s ⊢
  omega

def Attains (i : Nat) (x : Int) :=
  let h := fourTaps i x
  let d := val x (b4 i).den
  NormBound h d ∧ Order h d ∧ 0<val x (B i) ∧ h.H*val x (B i)=d*val x (M i) ∧
  0<2*d-h.H ∧ 2*d-h.H<d ∧ RealSafe d (2*d-h.H) h.w

theorem benchmark {i : Nat} (hi : i≤4) {x : Int} (hx : 0≤x) : Attains i x := by
  obtain ⟨g,b,m⟩ := fourBounds hi hx
  exact ⟨g,fourOrder hi x,b,m,(normPeak g).1,(normPeak g).2,fourSafe g⟩

example : Attains 1 0 := benchmark (by decide) (by decide)
example := fourWitness (fourBounds (i:=1) (x:=0) (by decide) (by decide)).1
#print axioms fourSafe
#print axioms fourWitness
#print axioms benchmark
end Sigma.Design
