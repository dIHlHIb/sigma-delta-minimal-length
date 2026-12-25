import Model
namespace Sigma.Five
def den : Int := 81274020445930
def peak : Int := 61891494203352
def feedback (v : Int → Int) (j : Int) : Int :=
    88028916044922*v (j-1)
    -5154846435063*v (j-20)
    -3406179106222*v (j-21)
    +2951920608113*v (j-60)
    -1145790665820*v (j-79)

theorem neg (v : Int → Int) (j : Int) :
    feedback (fun i => -v i) j = -feedback v j := by
  unfold feedback; dsimp only; omega

theorem rest (v : Int → Int) (j : Int) (h : ∀ i, i < j → v i = 0) :
    feedback v j = 0 := by
  unfold feedback
  rw [h (j-1) (by omega), h (j-20) (by omega), h (j-21) (by omega), h (j-60) (by omega), h (j-79) (by omega)]
  decide

-- The raw moments through degree 3, with integer denominators cleared.
def moment (d : Nat) : Int :=
  (88028916044922)*(1:Int)^d +
  (-5154846435063)*(20:Int)^d +
  (-3406179106222)*(21:Int)^d +
  (2951920608113)*(60:Int)^d +
  (-1145790665820)*(79:Int)^d
theorem order : peak*23750444315 = den*18086351316 ∧ moment 0 = den ∧
    moment 1 = 0 ∧ moment 2 = 0 ∧ moment 3 = 0 := by decide +kernel

theorem bound0 {s v n} (hist : History s v n) :
    feedback v n ≤ (-5154846435063)*v (n-20) + (-3406179106222)*v (n-21) + (2951920608113)*v (n-60) + 89174706710742*(s+1) := by
  have h1 := hist (n-1) (by omega)
  have h79 := hist (n-79) (by omega)
  unfold feedback
  omega

theorem bound1 {s v n} (hist : History s v n) :
    -feedback v (n-20) ≥ (-88028916044922)*v (n-21) - 12658736815218*(s+1) := by
  have h20 := hist (n-40) (by omega)
  have h21 := hist (n-41) (by omega)
  have h60 := hist (n-80) (by omega)
  have h79 := hist (n-99) (by omega)
  unfold feedback
  rw [show n-20-1 = n-21 by omega, show n-20-20 = n-40 by omega, show n-20-21 = n-41 by omega, show n-20-60 = n-80 by omega, show n-20-79 = n-99 by omega]
  omega

theorem bound2 {s v n} (hist : History s v n) :
    -feedback v (n-20) ≤ (5154846435063)*v (n-40) + (3406179106222)*v (n-41) + 92126627318855*(s+1) := by
  have h1 := hist (n-21) (by omega)
  have h60 := hist (n-80) (by omega)
  have h79 := hist (n-99) (by omega)
  unfold feedback
  rw [show n-20-1 = n-21 by omega, show n-20-20 = n-40 by omega, show n-20-21 = n-41 by omega, show n-20-60 = n-80 by omega, show n-20-79 = n-99 by omega]
  omega

theorem bound3 {s v n} (hist : History s v n) :
    feedback v (n-40) ≥ (88028916044922)*v (n-41) - 12658736815218*(s+1) := by
  have h20 := hist (n-60) (by omega)
  have h21 := hist (n-61) (by omega)
  have h60 := hist (n-100) (by omega)
  have h79 := hist (n-119) (by omega)
  unfold feedback
  rw [show n-40-1 = n-41 by omega, show n-40-20 = n-60 by omega, show n-40-21 = n-61 by omega, show n-40-60 = n-100 by omega, show n-40-79 = n-119 by omega]
  omega

theorem bound4 {s v n} (hist : History s v n) :
    feedback v (n-40) ≤ (-5154846435063)*v (n-60) + 95532806425077*(s+1) := by
  have h1 := hist (n-41) (by omega)
  have h21 := hist (n-61) (by omega)
  have h60 := hist (n-100) (by omega)
  have h79 := hist (n-119) (by omega)
  unfold feedback
  rw [show n-40-1 = n-41 by omega, show n-40-20 = n-60 by omega, show n-40-21 = n-61 by omega, show n-40-60 = n-100 by omega, show n-40-79 = n-119 by omega]
  omega

set_option maxHeartbeats 2000000 in
theorem localBound : Local den peak feedback := by
  intro s v n hs hist step revStep
  have main := step n
  have h0 := bound0 hist
  have h1 := bound1 hist
  have h2 := bound2 hist
  have h3 := bound3 hist
  have h4 := bound4 hist
  have a := revStep (n-20)
  have b := step (n-40)
  unfold Step at main a b
  rw [neg] at a
  dsimp only [den,peak] at main a b
  have x20 := hist (n-20) (by omega)
  have x21 := hist (n-21) (by omega)
  have x40 := hist (n-40) (by omega)
  have x41 := hist (n-41) (by omega)
  have x60 := hist (n-60) (by omega)
  omega

theorem safeAt79 : Safe den peak feedback :=
  safe (by decide) (by decide) neg rest localBound
#print axioms order
#print axioms safeAt79
end Sigma.Five

-- Reports for the remaining results.
#print axioms Sigma.Five.neg
#print axioms Sigma.Five.rest
#print axioms Sigma.Five.bound0
#print axioms Sigma.Five.bound1
#print axioms Sigma.Five.bound2
#print axioms Sigma.Five.bound3
#print axioms Sigma.Five.bound4
#print axioms Sigma.Five.localBound
