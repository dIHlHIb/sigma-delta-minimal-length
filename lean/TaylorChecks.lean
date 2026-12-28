import Taylor
import Five
import Seven
import Eight
import Family
namespace Sigma.Order

-- Coefficients of den - Σ h_j z^j. The existing feedback uses time
-- indices, so sampling at time zero puts lag j at index -j.
def polynomial (den : Int) (w : (Int → Int) → Int → Int) : Functional :=
  fun f => den * f 0 - w (fun i => f (-i)) 0

def Examples :=
  Root (polynomial Five.den Five.feedback) 4 ∧
  Root (polynomial Seven.den Seven.feedback) 7 ∧
  Root (polynomial Eight.den Eight.feedback) 7

theorem examples : Examples := by
  refine ⟨moment_to_order _ _ ?_ ?_,moment_to_order _ _ ?_ ?_,moment_to_order _ _ ?_ ?_⟩
  · intro f g
    simp only [polynomial,Five.feedback,Int.mul_sub]
    omega
  · intro k lt
    have e : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> decide +kernel
  · intro f g
    simp only [polynomial,Seven.feedback,Int.mul_sub]
    omega
  · intro k lt
    have e : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · intro f g
    simp only [polynomial,Eight.feedback,Int.mul_sub]
    omega
  · intro k lt
    have e : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

-- Applies to the variable-delay family at its cleared denominator.
theorem family (h : Family.Filter) (d : Int)
    (h0 : h.w (fun _ => 1) 0 = d) (h1 : h.w (fun j => -j) 0 = 0)
    (h2 : h.w (fun j => (-j)^2) 0 = 0) (h3 : h.w (fun j => (-j)^3) 0 = 0) :
    Root (polynomial d h.w) 4 := by
  apply moment_to_order
  · intro f g
    simp only [polynomial, Family.Filter.w, Int.mul_sub]
    omega
  intro k lt
  have e : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases e with rfl|rfl|rfl|rfl <;> simp [polynomial,h0,h1,h2,h3]
  simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using h1

#print axioms examples
#print axioms family
end Sigma.Order

