import Taylor

/- dIHlHIb. AI-made, no human review. The norm inequality alone is
   insufficient for trajectory necessity. -/
namespace Sigma.Dual

abbrev Taps := List (Int × Int)
def mass (ts : Taps) := (ts.map (fun t => if t.2 < 0 then -t.2 else t.2)).sum
def dot (ts : Taps) (f : Int → Int) := (ts.map (fun t => t.2 * f t.1)).sum
def Claim := ∀ (ts : Taps) (d : Int), 0 < d →
  (∀ t ∈ ts, 1 ≤ t.1 ∧ t.1 ≤ 40001) → Order.reproduce d ts 7 →
  2 * 2000000000000000000000000 * d <
    1996398962387994599879999 * d + 2000000000000000000000000 * mass ts

private theorem sub (ts : Taps) (f g) :
    dot ts (fun j => f j - g j) = dot ts f - dot ts g := by
  induction ts with
  | nil => simp [dot]
  | cons t ts ih =>
    unfold dot at *
    rw [List.map_cons,List.sum_cons,ih]
    simp only [List.map_cons,List.sum_cons,Int.mul_sub]
    omega

private theorem scale (ts : Taps) (a : Int) (f) :
    dot ts (fun j => a*f j) = a * dot ts f := by
  induction ts with
  | nil => simp [dot]
  | cons t ts ih =>
    unfold dot at *
    rw [List.map_cons,List.sum_cons,ih]
    simp only [List.map_cons,List.sum_cons,Int.mul_add,Int.mul_left_comm]

-- A polynomial of degree n can replace the monomial tests through n.
def Rep (n : Nat) (f : Int → Int) := ∀ (ts : Taps) (g : Int → Int) (b : Int),
  (∀ k : Nat, k ≤ n → dot ts (fun j => g j * j^k) = b * (0:Int)^k) →
  dot ts (fun j => g j * f j) = b * f 0

private theorem constant (n c) : Rep n (fun _ => c) := by
  intro ts g b h
  have z := h 0 (Nat.zero_le _)
  simp only [Int.pow_zero,Int.mul_one] at z
  simp only [Int.mul_comm _ c, scale,z]

private theorem variable_rep : Rep 1 id := by
  intro ts g b h
  simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul,id] using h 1 (by decide)

private theorem minus {n f g} (p : Rep n f) (q : Rep n g) :
    Rep n (fun j => f j - g j) := by
  intro ts u b h
  simp only [Int.mul_sub,sub,p ts u b h,q ts u b h]

private theorem powers (x : Int) (k l : Nat) : x^(k+l) = x^k * x^l := by
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

private theorem times {n m f g} (p : Rep n f) (q : Rep m g) :
    Rep (n+m) (fun j => f j * g j) := by
  intro ts u b h
  simp only [← Int.mul_assoc]
  apply q ts (fun j => u j * f j) (b * f 0)
  intro k hk
  have aux := p ts (fun j => u j * j^k) (b * (0:Int)^k) (by
    intro l hl
    simp only [Int.mul_assoc, ← powers]
    exact h (k+l) (by omega))
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using aux

def cube (x y : Int) := x * (4*(x*x) - 3*(y*y))
def test (y j : Int) :=
  let t := cube (j-(y+1)) y
  2*(t*t) - y^6

theorem reproduces (y : Int) : Rep 6 (test y) := by
  have x : Rep 1 (fun j => j-(y+1)) := minus variable_rep (constant 1 _)
  have t : Rep 3 (fun j => cube (j-(y+1)) y) :=
    times x (minus (times (constant 0 4) (times x x)) (constant 2 _))
  exact minus (times (constant 0 2) (times t t)) (constant 6 _)

private theorem sq (a : Int) : 0 ≤ a*a := by
  by_cases p : 0 ≤ a
  · exact Int.mul_nonneg p p
  simpa only [Int.neg_mul_neg] using
    Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -a by omega)

private theorem factor (x y : Int) : y^3 - cube x y = (y-x)*((y+2*x)*(y+2*x)) := by
  have two (a : Int) : 2*a = a+a := by omega
  have three (a : Int) : 3*a = a+a+a := by omega
  have four (a : Int) : 4*a = a+a+a+a := by omega
  simp only [cube,Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_one,two,three,four,
    Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem grid (j : Int) (lo : 1 ≤ j) (hi : j ≤ 40001) :
    -(20000^6) ≤ test 20000 j ∧ test 20000 j ≤ 20000^6 := by
  let x := j-(20000+1)
  let t := cube x 20000
  have a : 0 ≤ 20000^3 - t := by
    rw [show t = cube x 20000 from rfl, factor]
    exact Int.mul_nonneg (by unfold x; omega) (sq _)
  have b : 0 ≤ 20000^3 + t := by
    have e : cube (-x) 20000 = -t := by unfold t cube; rw [Int.neg_mul_neg, Int.neg_mul]
    rw [← Int.sub_neg, ← e, factor]
    exact Int.mul_nonneg (by unfold x; omega) (sq _)
  have c := Int.mul_nonneg a b
  rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm t ((20000:Int)^3)] at c
  have := sq t
  change -((20000:Int)^6) ≤ 2*(t*t)-20000^6 ∧ 2*(t*t)-20000^6 ≤ 20000^6
  omega

private theorem majorant (ts : Taps) (sites : ∀ t ∈ ts, 1 ≤ t.1 ∧ t.1 ≤ 40001) :
    dot ts (test 20000) ≤ mass ts * 20000^6 := by
  induction ts with
  | nil => simp [dot,mass]
  | cons t ts ih =>
    rw [List.forall_mem_cons] at sites
    specialize ih sites.2
    have p := grid t.1 sites.1.1 sites.1.2
    unfold mass dot at *
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Int.add_mul]
    apply Int.add_le_add _ ih
    split
    · have e := Int.mul_le_mul_of_nonneg_left p.1 (show 0 ≤ -t.2 by omega)
      simp only [Int.neg_mul_neg,Int.neg_mul] at e ⊢; omega
    exact Int.mul_le_mul_of_nonneg_left p.2 (by omega)

theorem norm_exclusion : Claim := by
  intro ts d pd sites h
  have e := reproduces 20000 ts (fun _ => 1) d (by
    intro k hk
    simp only [Int.one_mul]
    exact h k (by omega))
  simp only [Int.one_mul] at e
  have u := majorant ts sites
  rw [e, show test 20000 0 = 64115233603584172803840032 by decide +kernel] at u
  omega

#print axioms norm_exclusion
end Sigma.Dual
