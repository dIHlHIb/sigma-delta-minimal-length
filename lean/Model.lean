import Std
namespace Sigma
-- v j s is an integer enclosure sample at positive scale s.
-- Taking floor(s*v_j) satisfies the compatibility inequality.
abbrev Signal := Int → Int → Int
abbrev Feedback := (Int → Int) → Int → Int
def Precise (v : Signal) := ∀ j s r, 0 < s → 0 < r →
  r*v j s - r ≤ v j (r*s) ∧ v j (r*s) ≤ r*v j s + r
def Bounded (v : Signal) (j : Int) :=
  ∀ s : Int, 0 < s → -s-1 ≤ v j s ∧ v j s ≤ s+1

-- All coefficients and the peak have common denominator D.
-- w evaluates the numerator. The residual allowance 5D covers
-- rounding x, v and the feedback (absolute tap sum below 2D).
-- Both comparator choices at zero are allowed.
structure Run (D A : Int) (w : Feedback) (x v : Signal) (q : Int → Bool) : Prop where
  accurate : Precise v
  rest : ∀ j, j < 0 → ∀ s, v j s = 0
  peak : ∀ j s, 0 ≤ j → 0 < s → -A*s-D ≤ D*x j s ∧ D*x j s ≤ A*s+D
  step : ∀ j s, 0 ≤ j → 0 < s →
    let raw := D*x j s + w (fun t => v t s) j
    let bit := if q j then D*s else -(D*s)
    (if q j then -5*D ≤ raw else raw ≤ 5*D) ∧
    raw-bit-5*D ≤ D*v j s ∧ D*v j s ≤ raw-bit+5*D

def Safe (D A : Int) (w : Feedback) :=
  ∀ x v q, Run D A w x v q → ∀ j, Bounded v j

-- One directional consequence of the comparator for each step.
def Step (D A s : Int) (w : Feedback) (v : Int → Int) (j : Int) :=
  D*v j ≤ A*s+w v j-D*s+6*D ∨ (v j ≤ s+10 ∧ w v j ≤ A*s+6*D)
def History (s : Int) (v : Int → Int) (n : Int) :=
  ∀ j, j < n → -s-1 ≤ v j ∧ v j ≤ s+1
def Local (D A : Int) (w : Feedback) :=
  ∀ (s : Int) (v : Int → Int) (n : Int), 1000000000000 ≤ s → History s v n →
    (∀ j, Step D A s w v j) → (∀ j, Step D A s w (fun i => -v i) j) → v n ≤ s+100000000000

theorem signStep {D A x s h v : Int} {q : Bool}
    (pos : 0 < D) (hx : -A*s-D ≤ D*x ∧ D*x ≤ A*s+D)
    (r : (if q then -5*D ≤ D*x+h else D*x+h ≤ 5*D) ∧
      D*x+h-(if q then D*s else -(D*s))-5*D ≤ D*v ∧
      D*v ≤ D*x+h-(if q then D*s else -(D*s))+5*D) :
    D*v ≤ A*s+h-D*s+6*D ∨ (v ≤ s+10 ∧ h ≤ A*s+6*D) := by
  rw [Int.neg_mul] at hx
  cases q <;> simp only [Bool.false_eq_true,if_false,if_true] at r
  · right; constructor
    · apply Int.le_of_mul_le_mul_left _ pos; rw [Int.mul_add, Int.mul_comm D 10]; omega
    omega
  left; omega

theorem safe {D A : Int} {w : Feedback} (pos : 0 < D) (pa : 0 ≤ A)
    (neg : ∀ v j, w (fun i => -v i) j = -w v j)
    (zero : ∀ v j, (∀ i, i < j → v i = 0) → w v j = 0)
    (localStep : Local D A w) : Safe D A w := by
  intro x v q h
  have base (j : Int) (hj : j < 0) : Bounded v j := by
    intro s hs; rw [h.rest j hj]; omega
  have ind (j : Int) (prev : ∀ i, i < j → Bounded v i) : Bounded v j := by
    intro s hs
    let r : Int := 1000000000000
    let t := r*s
    have ht : 1000000000000 ≤ t := by unfold t r; omega
    let a := fun i => v i t
    have hist : History t a j := fun i hi => prev i hi t (by omega)
    have st (i) : Step D A t w a i ∧ Step D A t w (fun u => -a u) i := by
      unfold Step; rw [neg]; dsimp only
      by_cases e : i < 0
      · have f : w a i = 0 := zero a i (fun u hu => h.rest u (by omega) t)
        have g : a i = 0 := h.rest i e t
        have := Int.mul_nonneg pa (show 0 ≤ t by omega)
        rw [f,g]; constructor <;> right <;> omega
      have hx := h.peak i t (by omega) (by omega)
      have hy := h.step i t (by omega) (by omega)
      refine ⟨signStep (q:=q i) pos hx hy,?_⟩
      apply signStep (x:= -x i t) (q:= !(q i)) pos
      · rw [Int.mul_neg,Int.neg_mul]; rw [Int.neg_mul] at hx; omega
      dsimp only [a] at *
      rw [Int.mul_neg,Int.mul_neg]
      cases u : q i <;> simp only [u,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] at hy ⊢ <;> omega
    have p := localStep t a j ht hist (fun i => (st i).1) (fun i => (st i).2)
    have m := localStep t (fun i => -a i) j ht
      (fun i hi => by have := hist i hi; dsimp; omega) (fun i => (st i).2) (by intro i; simp only [Int.neg_neg]; exact (st i).1)
    have u := h.accurate j s r hs (by unfold r; decide)
    dsimp only [a,t,r] at p m u
    omega
  have upto (n : Nat) (i : Int) (hi : i < n) : Bounded v i := by
    induction n generalizing i with
    | zero => exact base i (by omega)
    | succ n ih => exact ind i (fun j hj => ih j (by omega))
  exact fun j => upto (j.toNat+1) j (by omega)
#print axioms safe
end Sigma

-- Reports for the remaining results.
#print axioms Sigma.signStep
