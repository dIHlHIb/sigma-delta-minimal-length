import Five
import Seven
import Eight
namespace Sigma.Five

-- The conditions of `Run` can hold. The bits alternate from the start,
-- the error is one half in size with the opposite sign, and the input is
-- whatever the recursion then requires.
def bit (j : Int) : Bool := j % 2 == 0
def err : Signal := fun j s =>
  if j < 0 then 0 else if j % 2 = 0 then -(s/2) else s/2
def input : Signal := fun j s =>
  (den*err j s + (if bit j then den*s else -(den*s)) - feedback (fun t => err t s) j)/den

theorem running : Run den peak feedback input err bit := by
  have divide (a : Int) : den*(a/den) ≤ a ∧ a < den*(a/den)+den := by
    have := Int.ediv_add_emod a den
    have := Int.emod_nonneg a (show den ≠ 0 by decide)
    have := Int.emod_lt_of_pos a (show 0 < den by decide)
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro j s r hs hr
    have a := Int.ediv_add_emod s 2
    have b := Int.emod_nonneg s (show (2:Int) ≠ 0 by decide)
    have c := Int.emod_lt_of_pos s (show (0:Int) < 2 by decide)
    have e : r*s = 2*(r*(s/2)) + r*(s%2) := by
      rw [← Int.mul_assoc,Int.mul_comm 2 r,Int.mul_assoc,← Int.mul_add,a]
    have f : 0 ≤ r*(s%2) ∧ r*(s%2) ≤ r := by
      rcases (show s%2 = 0 ∨ s%2 = 1 by omega) with g|g <;> rw [g] <;> omega
    unfold err
    split
    · omega
    split
    · rw [Int.mul_neg]; omega
    omega
  · intro j hj s
    exact if_pos hj
  · intro j s hj hs
    have d := divide (den*err j s + (if bit j then den*s else -(den*s)) - feedback (fun t => err t s) j)
    have even (k : Int) (h : k % 2 = 0) : -(s/2) ≤ err k s ∧ err k s ≤ 0 := by
      unfold err; split <;> (try split) <;> omega
    have odd (k : Int) (h : k % 2 = 1) : 0 ≤ err k s ∧ err k s ≤ s/2 := by
      unfold err; split <;> (try split) <;> omega
    unfold input
    generalize (den*err j s + (if bit j then den*s else -(den*s)) - feedback (fun t => err t s) j)/den = y at d
    unfold feedback at d
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with g|g
    · have q : bit j = true := by simp [bit,g]
      have e0 : err j s = -(s/2) := by unfold err; rw [if_neg (by omega),if_pos g]
      have e1 := odd (j-1) (by omega)
      have e2 := even (j-20) (by omega)
      have e3 := odd (j-21) (by omega)
      have e4 := even (j-60) (by omega)
      have e5 := odd (j-79) (by omega)
      rw [q] at d
      dsimp only [den,peak] at *
      simp only [if_true] at d
      rcases (show s = 1 ∨ s = 2 ∨ 3 ≤ s by omega) with z|z|z <;> omega
    · have q : bit j = false := by simp [bit,g]
      have e0 : err j s = s/2 := by unfold err; rw [if_neg (by omega),if_neg (by omega)]
      have e1 := even (j-1) (by omega)
      have e2 := odd (j-20) (by omega)
      have e3 := even (j-21) (by omega)
      have e4 := odd (j-60) (by omega)
      have e5 := even (j-79) (by omega)
      rw [q] at d
      dsimp only [den,peak] at *
      simp only [Bool.false_eq_true,if_false] at d
      rcases (show s = 1 ∨ s = 2 ∨ 3 ≤ s by omega) with z|z|z <;> omega
  · intro j s hj hs
    have d := divide (den*err j s + (if bit j then den*s else -(den*s)) - feedback (fun t => err t s) j)
    unfold input
    generalize feedback (fun t => err t s) j = w at d ⊢
    generalize (den*err j s + (if bit j then den*s else -(den*s)) - w)/den = y at d ⊢
    dsimp only
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with g|g
    · have q : bit j = true := by simp [bit,g]
      have e : err j s = -(s/2) := by unfold err; rw [if_neg (by omega),if_pos g]
      rw [q,e] at d ⊢
      dsimp only [den] at d ⊢
      simp only [if_true] at d ⊢
      omega
    · have q : bit j = false := by simp [bit,g]
      have e : err j s = s/2 := by unfold err; rw [if_neg (by omega),if_neg (by omega)]
      rw [q,e] at d ⊢
      dsimp only [den] at d ⊢
      simp only [Bool.false_eq_true,if_false] at d ⊢
      omega

theorem example79 : ∀ j, Bounded err j := safeAt79 input err bit running

-- The moments use the same taps as the recursion. Feeding the powers of the
-- lag into the feedback at time zero gives the moment of that degree.
theorem sameTaps (d : Nat) : feedback (fun i => (-i)^d) 0 = moment d := by
  unfold feedback moment
  simp only [Int.zero_sub,Int.neg_neg]
  omega
end Sigma.Five
theorem Sigma.Seven.sameTaps (d : Nat) : feedback (fun i => (-i)^d) 0 = moment d := by
  unfold feedback moment
  simp only [Int.zero_sub,Int.neg_neg]
  omega
theorem Sigma.Eight.sameTaps (d : Nat) : feedback (fun i => (-i)^d) 0 = moment d := by
  unfold feedback moment
  simp only [Int.zero_sub,Int.neg_neg]
  omega

-- Reports for the remaining results.
#print axioms Sigma.Five.running
#print axioms Sigma.Five.example79
#print axioms Sigma.Five.sameTaps
#print axioms Sigma.Seven.sameTaps
#print axioms Sigma.Eight.sameTaps
