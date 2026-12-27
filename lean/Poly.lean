import Std
namespace Sigma.Poly
abbrev P := List Int
def add : P → P → P
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b)::add as bs
def scale (c : Int) : P → P
  | [] => []
  | a::as => (c*a)::scale c as
def mul : P → P → P
  | [], _ => []
  | a::as, b => add (scale a b) (0::mul as b)
def eval (t : Int) : P → Int
  | [] => 0
  | a::as => a+t*eval t as

theorem evAdd (t : Int) (a b : P) : eval t (add a b)=eval t a+eval t b := by
  induction a generalizing b with
  | nil => simp [add,eval]
  | cons c a ih =>
    cases b with
    | nil => simp [add,eval]
    | cons d b => rw [add,eval,ih,eval,eval,Int.mul_add];omega

theorem evScale (t c : Int) (a : P) : eval t (scale c a)=c*eval t a := by
  induction a with
  | nil => simp [scale,eval]
  | cons d a ih => rw [scale,eval,ih,eval,Int.mul_add,Int.mul_left_comm t c]
theorem evMul (t : Int) (a b : P) : eval t (mul a b)=eval t a*eval t b := by
  induction a with
  | nil => simp [mul,eval]
  | cons d a ih =>
    rw [mul,evAdd,evScale,eval,ih,Int.zero_add,eval,Int.add_mul,Int.mul_assoc]

def nn (a : P) := a.all (fun x => decide (0≤x))
def pos (a : P) := decide (0<a.headD 0) && nn a
def zero (a : P) := a.all (fun x => decide (x=0))
theorem nonnegative {a : P} (h : nn a=true) {t : Int} (ht : 0≤t) : 0≤eval t a := by
  induction a with
  | nil => exact Int.le_refl _
  | cons d a ih =>
    simp only [nn,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Int.add_nonneg h.1 (Int.mul_nonneg ht (ih h.2))
theorem positive {a : P} (h : pos a=true) {t : Int} (ht : 0≤t) : 0<eval t a := by
  cases a with
  | nil => simp [pos] at h
  | cons d a =>
    simp only [nn,pos,List.headD_cons,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [eval];have := Int.mul_nonneg ht (nonnegative (a:=a) h.2.2 ht);omega
theorem ident {a : P} (h : zero a=true) (t : Int) : eval t a=0 := by
  induction a with
  | nil => rfl
  | cons d a ih =>
    simp only [zero,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [eval,h.1,ih h.2,Int.mul_zero,Int.add_zero]

inductive Expr
  | c (a : Int)
  | x
  | plus (a b : Expr)
  | sub (a b : Expr)
  | times (a b : Expr)
instance : Add Expr := ⟨Expr.plus⟩
instance : Sub Expr := ⟨Expr.sub⟩
instance : Mul Expr := ⟨Expr.times⟩
instance (n : Nat) : OfNat Expr n := ⟨Expr.c n⟩
def poly : Expr → P
  | .c a => [a]
  | .x => [0,1]
  | .plus a b => add (poly a) (poly b)
  | .sub a b => add (poly a) (scale (-1) (poly b))
  | .times a b => mul (poly a) (poly b)
def val (t : Int) : Expr → Int
  | .c a => a
  | .x => t
  | .plus a b => val t a+val t b
  | .sub a b => val t a-val t b
  | .times a b => val t a*val t b

theorem sound (t : Int) (a : Expr) : eval t (poly a) = val t a := by
  induction a <;> simp_all [eval,poly,val,evAdd,evScale,evMul,Int.sub_eq_add_neg]

def check (a : Expr) := pos (poly a)
def eq (a b : Expr) := zero (poly (a-b))
theorem checked {a : Expr} (h : check a=true) {t : Int} (ht : 0≤t) : 0<val t a :=
  (sound t a) ▸ positive (a:=poly a) h ht
theorem equal {a b : Expr} (h : eq a b=true) (t : Int) : val t a = val t b := by
  have e := ident (a:=poly (a-b)) h t
  rw [sound] at e;change val t a-val t b=0 at e;omega
theorem cval (t c : Int) : val t (.c c)=c := rfl
theorem xval (t : Int) : val t .x=t := rfl
theorem number (t : Int) (n : Nat) : val t (OfNat.ofNat n)=Int.ofNat n := rfl
theorem plus (t : Int) (a b : Expr) : val t (a+b) = val t a+val t b := rfl
theorem minus (t : Int) (a b : Expr) : val t (a-b) = val t a-val t b := rfl
theorem times (t : Int) (a b : Expr) : val t (a*b) = val t a*val t b := rfl
#print axioms checked
#print axioms equal
end Sigma.Poly
