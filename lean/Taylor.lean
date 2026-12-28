import Std
/- dIHlHIb. AI-made, no human review.
   For p = sum c_j z^j, store the pairing f ↦ sum c_j f(j).
   Indices are integers, so zero coefficients need no special cases.
   Clearing a common positive denominator preserves the vanishing tests. -/
namespace Sigma.Order

abbrev Functional := (Int → Int) → Int
def Subtractive (p : Functional) :=
  ∀ f g : Int → Int, p (fun i => f i - g i) = p f - p g

def deriv (p : Functional) : Functional := fun f => p (fun i => i * f (i-1))
def iterate (p : Functional) : Nat → Functional
  | 0 => p
  | k+1 => iterate (deriv p) k

def Root (p : Functional) (r : Nat) :=
  ∀ k, k < r → iterate p k (fun _ => 1) = 0
def Moments (p : Functional) (r : Nat) :=
  ∀ k : Nat, k < r → p (fun j => j^k) = 0

def Claim := ∀ p r, Subtractive p → Moments p r → Root p r

-- Monomial rule, with evaluation at 1 given by the constant test function 1.
def term (c j : Int) : Functional := fun f => c * f j

theorem term_deriv (c j) : deriv (term c j) = term (c*j) (j-1) := by
  funext f; exact (Int.mul_assoc _ _ _).symm

theorem sub_deriv (p q : Functional) :
    deriv (fun f => p f - q f) = fun f => deriv p f - deriv q f := rfl

private theorem mixed (p : Functional) (r : Nat) (sub : Subtractive p) (h : Moments p r)
    (d k : Nat) (lt : d+k < r) : p (fun i => i^d * (i-1)^k) = 0 := by
  induction k generalizing d with
  | zero => simpa only [Int.pow_zero,Int.mul_one] using h d lt
  | succ k ih =>
    have e : (fun i : Int => i^d * (i-1)^(k+1)) =
        fun i => i^(d+1) * (i-1)^k - i^d * (i-1)^k := by
      funext i
      rw [Int.pow_succ, Int.pow_succ, Int.mul_sub, Int.mul_one, Int.mul_sub,
        Int.mul_assoc, Int.mul_comm i ((i-1)^k)]
    rw [e, sub, ih (d+1) (by omega), ih d (by omega), Int.sub_zero]

theorem moment_to_order : Claim := by
  intro p r
  induction r generalizing p with
  | zero => intro _ _ k hk; omega
  | succ r ih =>
    intro sub h k hk
    cases k with
    | zero =>
      have a := h 0 (by omega)
      simp only [Int.pow_zero] at a
      exact a
    | succ k =>
      have s : Subtractive (deriv p) := by
        intro f g
        simp only [deriv,Int.mul_sub]
        exact sub _ _
      have m : Moments (deriv p) r := by
        intro d hd
        simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul,deriv] using mixed p (r+1) sub h 1 d (by omega)
      exact ih _ s m k (by omega)

-- A measure supported at positive lags cannot reproduce evaluation at
-- zero on degrees 0,...,r-1 with fewer than r atoms.
def reproduce (den : Int) (ts : List (Int × Int)) (r : Nat) :=
  ∀ k : Nat, k < r → (ts.map (fun t => t.2 * t.1^k)).sum = den * (0:Int)^k

def Minimum := ∀ (den : Int) (ts : List (Int × Int)) r, den ≠ 0 → (∀ t ∈ ts, (0:Int) < t.1) →
  reproduce den ts r → r ≤ ts.length

private theorem remove (j c : Int) (ts : List (Int × Int)) (k : Nat) :
    (ts.map (fun t => t.2 * (t.1-j) * t.1^k)).sum =
      (((j,c)::ts).map (fun t => t.2 * t.1^(k+1))).sum -
        j * (((j,c)::ts).map (fun t => t.2 * t.1^k)).sum := by
  have aux : ∀ l : List (Int × Int), (l.map (fun t => t.2 * (t.1-j) * t.1^k)).sum =
      (l.map (fun t => t.2 * t.1^(k+1))).sum - j * (l.map (fun t => t.2 * t.1^k)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp only [List.map_cons,List.sum_cons,Int.mul_add,Int.pow_succ,Int.mul_sub,
        Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
      omega
  simpa using aux ((j,c)::ts)

theorem minimum_taps : Minimum := by
  intro den ts r
  induction r generalizing den ts with
  | zero => intros; omega
  | succ r ih =>
    intro nz pos h
    cases ts with
    | nil =>
      have := h 0 (by omega)
      simp [Ne.symm nz] at this
    | cons t ts =>
      rcases t with ⟨j,c⟩
      have jp : 0 < j := pos (j,c) (by simp)
      let rest := ts.map fun t => (t.1, t.2 * (t.1-j))
      have e : reproduce (-(j*den)) rest r := by
        intro k hk
        unfold rest
        rw [List.map_map]
        change (ts.map (fun t => t.2 * (t.1-j) * t.1^k)).sum = _
        rw [remove j c, h (k+1) (by omega), h k (by omega), Int.pow_succ]
        simp [Int.mul_assoc,Int.neg_mul]
      have b := ih _ rest (by
        intro n
        have z : j*den = 0 := by omega
        rcases Int.mul_eq_zero.mp z with u|u <;> omega) (by
          intro x hx
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
          exact pos t (by simp [ht])) e
      simp [rest] at b
      simpa using b

#print axioms moment_to_order
#print axioms minimum_taps
end Sigma.Order

