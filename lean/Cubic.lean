import FourSafe
namespace Sigma.Design
open Poly
-- The interpolation benchmark has a direct dual certificate on the grid.
def zpoly (n t z : Int) := z*z*z-(n*n-n*t+t*t)*z
def cubic (n t j : Int) := zpoly n t (n+2-2*j)

theorem factor (n t z : Int) :
    zpoly n t z + n*t*(n-t) = (z+n)*(z-t)*(z-(n-t)) := by
  simp only [zpoly,Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,
    Int.mul_comm,Int.mul_left_comm];omega

theorem lowerGrid (n t z : Int) (h : -n≤z) (near : n-2≤2*t ∧ 2*t≤n+2)
    (parity : (z-t)%2=0 ∧ (z-n)%2=0) :
    -(n*t*(n-t)) ≤ zpoly n t z := by
  have hz : 0≤z+n := by omega
  have ht : 0≤(z-t)*(z-(n-t)) := by
    by_cases p : z<t
    · have e := Int.mul_nonneg (show 0≤ -(z-t) by omega) (show 0≤ -(z-(n-t)) by omega)
      rw [Int.neg_mul,Int.mul_neg,Int.neg_neg] at e;exact e
    by_cases q : z=t
    · rw [q,Int.sub_self,Int.zero_mul];omega
    exact Int.mul_nonneg (by omega) (by omega)
  have a := Int.mul_nonneg hz ht
  rw [←Int.mul_assoc,←factor] at a;omega

theorem cubicGrid {i : Nat} {x : Int} (hi : i≤4)
    (r : Int) (lo : 1≤r) (up : r≤val x (L i)) :
    -val x (B i) ≤ cubic (val x (L i)-1) (val x (t i)) r ∧
    cubic (val x (L i)-1) (val x (t i)) r ≤ val x (B i) := by
  let n := val x (L i)-1
  let w := val x (t i)
  let z := n+2-2*r
  have zlo : -n≤z := by unfold z n;omega
  have zhi : -n≤ -z := by unfold z n;omega
  have near : n-2≤2*w ∧ 2*w≤n+2 ∧ (w-n)%2=0 := by
    have two (q : Int) : val q 2=2 := rfl
    unfold w n
    simp only [t,L,a,times,plus,minus,one,two,fourVal,cval,xval,twenty]
    split <;> simp only [plus,xval,twenty,one,two] <;> omega
  have a := lowerGrid n w z zlo ⟨near.1,near.2.1⟩ (by unfold z;omega)
  have b := lowerGrid n w (-z) zhi ⟨near.1,near.2.1⟩ (by unfold z;omega)
  have flip : zpoly n w (-z) = -zpoly n w z := by
    simp only [zpoly,Int.neg_mul,Int.mul_neg,Int.neg_neg];omega
  rw [flip] at b
  change -(n*w*(n-w)) ≤ zpoly n w z ∧ zpoly n w z ≤ n*w*(n-w)
  omega

-- Rational taps as numerators with a common positive denominator.
abbrev Coeff := List (Int × Int)
def dot (h : Coeff) (p : Int → Int) : Int :=
  match h with
  | [] => 0
  | (i,a)::l => a*p i + dot l p
def mass (h : Coeff) : Int :=
  match h with
  | [] => 0
  | (_,a)::l => (if a<0 then -a else a) + mass l

theorem dotBound (h : Coeff) (p : Int → Int) (b : Int)
    (ok : ∀ c ∈ h, -b≤p c.1 ∧ p c.1≤b) : dot h p≤mass h*b := by
  induction h with
  | nil => simp [mass,dot]
  | cons c l ih =>
    obtain ⟨i,a⟩ := c
    have m := ih (fun c e => ok c (List.mem_cons_of_mem _ e))
    have e : -b≤p i ∧ p i≤b := ok (i,a) (by simp)
    rw [dot,mass,Int.add_mul]
    split
    · have z := Int.mul_le_mul_of_nonneg_left e.1 (show 0≤ -a by omega)
      simp only [Int.mul_neg,Int.neg_mul,Int.neg_neg] at z ⊢;omega
    have z := Int.mul_le_mul_of_nonneg_left e.2 (show 0≤a by omega);omega

def polynomial (a b c d j : Int) := a+b*j+c*(j*j)+d*(j*j*j)
theorem expand (n w : Int) : cubic n w =
    polynomial (zpoly n w (n+2)) (2*(n*n-n*w+w*w)-6*(n+2)*(n+2))
      (12*(n+2)) (-8) := by
  funext j
  generalize h : n+2=k
  unfold cubic
  rw [h]
  have six (x : Int) : 6*x = x+x+x+x+x+x := by omega
  have twelve (x : Int) : 12*x = 6*x+6*x := by omega
  have eight (x : Int) : 8*x = 2*x+6*x := by omega
  simp only [polynomial,zpoly,Int.neg_mul,Int.mul_neg,eight,twelve,six,twice]
  simp only [polynomial,zpoly,Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,
    Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem linear (h : Coeff) (a b c d : Int) :
    dot h (polynomial a b c d) =
    a*dot h (fun _ => 1)+b*dot h id+c*dot h (fun j => j*j)+d*dot h (fun j => j*j*j) := by
  induction h with
  | nil => simp [dot]
  | cons x l ih =>
    obtain ⟨i,y⟩ := x
    simp only [dot,ih,id,polynomial,Int.mul_one,Int.mul_add,Int.mul_left_comm y a,
      Int.mul_left_comm y b,Int.mul_left_comm y c,Int.mul_left_comm y d,Int.mul_comm y a]
    omega

theorem minimumNorm {i : Nat} {x : Int} (hi : i≤4)
    (h : Coeff) (d : Int)
    (sites : ∀ c ∈ h, 1≤c.1 ∧ c.1≤val x (L i))
    (m0 : dot h (fun _ => 1)=d) (m1 : dot h id=0)
    (m2 : dot h (fun j => j*j)=0) (m3 : dot h (fun j => j*j*j)=0) :
    val x (M i)*d ≤ mass h*val x (B i) := by
  have b := dotBound h _ _ (fun c e => cubicGrid hi c.1 (sites _ e).1 (sites _ e).2)
  rw [expand,linear,m0,m1,m2,m3,Int.mul_zero,Int.mul_zero,Int.mul_zero,
    Int.add_zero,Int.add_zero,Int.add_zero] at b
  exact b

-- At L = 79 the same four entries attain equality.
def entries : Coeff :=
  let h := fourTaps 0 0
  [(1,h.c),(h.b,-h.p),(h.f,h.u),(h.L,-h.v)]

theorem norm79 :
    let d := val 0 (b4 0).den
    0<d ∧ val 0 (M 0)*d=mass entries*val 0 (B 0) ∧
    ∀ (h : Coeff), (∀ c ∈ h, 1≤c.1 ∧ c.1≤79) →
      dot h (fun _ => 1)=d → dot h id=0 → dot h (fun j => j*j)=0 →
      dot h (fun j => j*j*j)=0 → mass entries ≤ mass h := by
  intro d
  have e : val 0 (M 0)*d=mass entries*val 0 (B 0) := by decide +kernel
  refine ⟨by decide +kernel,e,?_⟩
  intro h sites l m n p
  have u := minimumNorm (x:=0) (i:=0) (by decide) h d sites l m n p
  rw [e] at u
  exact Int.le_of_mul_le_mul_right u (by decide +kernel)
example : dot entries (fun _ => 1)=val 0 (b4 0).den ∧ dot entries id=0 ∧
    dot entries (fun j => j*j)=0 ∧ dot entries (fun j => j*j*j)=0 := by decide +kernel
#print axioms norm79
#print axioms cubicGrid
#print axioms minimumNorm
end Sigma.Design
