import Family
import Case0
import Case1
import Case2
import Case3
namespace Sigma.Design
open Poly Family

theorem tables {i : Nat} (hi : i≤3) : basics i ∧ ∀ y, window i y := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · exact ⟨base0,by intro y;cases y;exact bounds0false;exact bounds0true⟩
  · exact ⟨base1,by intro y;cases y;exact bounds1false;exact bounds1true⟩
  · exact ⟨base2,by intro y;cases y;exact bounds2false;exact bounds2true⟩
  exact ⟨base3,by intro y;cases y;exact bounds3false;exact bounds3true⟩

-- Integer numerator filter and common denominator W*r.
def taps (i : Nat) (x r : Int) : Filter :=
  ⟨val x (b i),val x (f i),val x (L i),val x (C i)*r,val x (P i)*r,
   val x (S i)*r,val x (U i)*r,val x (V i)*r⟩

variable {x r e : Int} {i : Nat}
theorem one (x : Int) : val x 1=1 := rfl
theorem three (x : Int) : val x 3=3 := rfl
theorem fourVal (x : Int) : val x 4=4 := rfl
theorem twenty (x : Int) : val x 20=20 := rfl
theorem twice (a : Int) : 2*a = a+a := by omega
theorem double (a : Int) : a*2 = a+a := by omega
theorem indices (hi : i≤3) (hx : 0≤x) :
    1<val x (b i) ∧ val x (b i)+1<val x (f i) ∧ val x (f i)<val x (L i) ∧
    (val x (f i)=3*val x (b i) ∨ val x (f i)=3*val x (b i)+1) ∧
    val x (L i)=4*(x+20)+(i:Int)-1 := by
  simp only [L,f,b,a,plus,minus,times,cval,xval,one,three,fourVal,twenty]
  split <;> split <;> simp only [a,plus,times,one,three,fourVal,twenty,xval] <;> simp only [true_or,or_true,and_true] <;> omega

theorem tchoice (i : Nat) (x r : Int) :
    (taps i x r).T = val x (T i)*r := by
  by_cases h : i=2
  · subst i
    change (if 3*(x+20)+1=3*(x+20) then _ else _) = _
    rw [if_neg (by omega)];rfl
  unfold Family.Filter.T taps
  simp only [f,T,if_neg h,times,three,if_true]

theorem firstScaled {c p s W r e H : Int} (hr : 0<r)
    (h : e*(c*(p+W)+s*p) ≤ 2*s*p*(c-W)*r) :
    c*r*((p*r+W*r)*e) ≤ s*r*(p*r*(2*(c*r)-H*r-((2*W-H)*r+e))) := by
  have z := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right h
    (Int.le_of_lt hr)) (Int.le_of_lt hr)
  simp only [twice,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_add,Int.mul_assoc,
    Int.mul_left_comm,Int.mul_comm] at z ⊢
  omega

theorem secondScaled {p u t W r e : Int} (hr : 0<r)
    (h : e*((p*p+p*W+W*W)*u+p*p*t) ≤ 2*p*p*t*u*r) :
    u*r*((p*r*(p*r+W*r)+W*r*(W*r))*e) + t*r*(p*r*(p*r*e)) ≤
      t*r*(u*r*(p*r*(p*r*2))) := by
  have z := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hr)) (Int.le_of_lt hr)) (Int.le_of_lt hr)
  simp only [twice,double,Int.add_mul,Int.mul_add,Int.mul_assoc,
    Int.mul_left_comm,Int.mul_comm] at z ⊢
  omega

def common (i : Nat) (x r : Int) := val x (W i)*r
def peak (i : Nat) (x r e : Int) := (2*val x (W i)-val x (H i))*r+e

theorem certify (hi : i≤3) (hx : 0≤x) (hr : 0<r) (he : 0≤e)
    (limit : ∀ y, e*val x (den i y) ≤ val x (num i y)*r) :
    Good (taps i x r) (common i x r) (peak i x r e) := by
  obtain ⟨d,c,p,s,u,v,h,_⟩ := (tables hi).1
  obtain ⟨ib,_,il,if',_⟩ := indices hi hx
  have cd : val x (W i) < val x (C i) := by
    have z := checked c hx;rw [minus] at z;omega
  have hh : 0 < 2*val x (W i)-val x (H i) := checked h hx
  have pa := Int.mul_pos hh hr
  have hn : (taps i x r).H = val x (H i)*r := by
    simp only [Filter.H,taps,H,plus,Int.add_mul]
  have de : peak i x r e + (taps i x r).H - 2*common i x r = e := by
    rw [hn];unfold peak common;rw [Int.sub_mul,Int.mul_assoc];omega
  refine ⟨Int.mul_pos (checked d hx) hr,by unfold peak;omega,ib,if',il,
    Int.mul_lt_mul_of_pos_right cd hr,Int.mul_pos (checked p hx) hr,
    Int.mul_pos (checked s hx) hr,Int.mul_pos (checked u hx) hr,
    Int.mul_pos (checked v hx) hr,?_,?_,?_⟩
  · rw [hn];unfold common;rw [Int.sub_mul,Int.mul_assoc] at pa;omega
  · rw [de,hn]
    exact firstScaled (c:=val x (C i)) (p:=val x (P i)) (s:=val x (S i))
      (W:=val x (W i)) (H:=val x (H i)) hr (limit false)
  rw [de,tchoice]
  exact secondScaled (p:=val x (P i)) (u:=val x (U i)) (t:=val x (T i))
    (W:=val x (W i)) hr (limit true)

def chooseSecond (i : Nat) (x : Int) : Bool :=
  decide (val x (num i true)*val x (den i false) ≤ val x (num i false)*val x (den i true))
def ratio (i : Nat) (x : Int) := val x (den i (chooseSecond i x))
def bonus (i : Nat) (x : Int) := val x (num i (chooseSecond i x))
def D (i : Nat) (x : Int) := common i x (ratio i x)
def A (i : Nat) (x : Int) := peak i x (ratio i x) (bonus i x)
def filter (i : Nat) (x : Int) := taps i x (ratio i x)

theorem valid (hi : i≤3) (hx : 0≤x) : Good (filter i x) (D i x) (A i x) := by
  obtain ⟨n,d,_⟩ := (tables hi).2 (chooseSecond i x)
  apply certify hi hx (checked d hx) (Int.le_of_lt (checked n hx))
  intro y
  unfold chooseSecond
  by_cases k : val x (num i true)*val x (den i false) ≤ val x (num i false)*val x (den i true)
  · rw [decide_eq_true k]
    cases y
    · exact k
    exact Int.le_refl _
  rw [decide_eq_false k]
  cases y
  · exact Int.le_refl _
  exact Int.le_of_lt (Int.lt_of_not_ge k)

-- A/D lies strictly between 2 - M/B + 1/cube and 2 - M'/B'.
def Interval (i : Nat) (x : Int) : Prop :=
  0<val x (B i) ∧ 0<val x (B (i+1)) ∧ 0<val x cube ∧
  val x cube*(val x (M i)*D i x-val x (B i)*(2*D i x-A i x)) > val x (B i)*D i x ∧
  val x (B (i+1))*(2*D i x-A i x)>val x (M (i+1))*D i x

theorem interval (hi : i≤3) (hx : 0≤x) : Interval i x := by
  obtain ⟨_,_,_,_,_,_,_,m,n,_⟩ := (tables hi).1
  obtain ⟨_,_,l,u⟩ := (tables hi).2 (chooseSecond i x)
  have a0 : 0<val x a := show 0<x+20 by omega
  have z : 2*D i x-A i x=val x (adjusted i (chooseSecond i x)) := by
    change 2*(val x (W i)*ratio i x)-((2*val x (W i)-val x (H i))*ratio i x+bonus i x)
      = val x (H i)*ratio i x-bonus i x
    rw [Int.sub_mul,Int.mul_assoc];omega
  refine ⟨checked m hx,checked n hx,Int.mul_pos (Int.mul_pos
    (Int.mul_pos (show 0<(4:Int) by decide) a0) a0) a0,?_⟩
  rw [z]
  have lo := checked l hx;have up := checked u hx
  rw [lower,minus,times,minus,times,times,times,times,times,
    Int.mul_assoc (val x (M i)),Int.mul_assoc (val x (B i))] at lo
  rw [upper,minus,times,times,times,Int.mul_assoc (val x (M (i+1)))] at up
  unfold D common ratio
  omega
#print axioms tables
#print axioms certify
#print axioms valid
#print axioms interval
end Sigma.Design
