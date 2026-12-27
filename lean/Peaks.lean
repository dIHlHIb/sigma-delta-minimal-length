import FourSafe
namespace Sigma
-- Permit a separate rational denominator for the input peak.
structure AtPeak (d a b : Int) (w : Feedback) (x v : Stream) (q : Int → Bool) : Prop where
  rest : ∀ j, j<0 → v j = zero
  peak : ∀ j, 0≤j → NN (fun s => a*s + b*samples x j s) ∧
                     NN (fun s => a*s - b*samples x j s)
  compare : ∀ j, 0≤j → NN (fun s => bitVal (q j) (raw d w x v j s))
  recursion : ∀ j, 0≤j → EqZero (fun s =>
    raw d w x v j s - d*bitVal (q j) s - d*samples v j s)

def Handles (d a b : Int) (w : Feedback) :=
  ∀ x v q, AtPeak d a b w x v q → ∀ j,
    NN (fun s => s + samples v j s) ∧ NN (fun s => s - samples v j s)

theorem compareNN {d b : Int} {f g : Int → Int} (pd : 0<d) (pb : 0<b)
    (le : ∀ s, 0<s → d*f s ≤ b*g s) (h : NN f) : NN g := by
  intro k hk
  obtain ⟨m,hm,t⟩ := h (k*d) (Int.mul_pos hk pd)
  refine ⟨m,hm,?_⟩
  intro r hr
  have hs := Int.mul_pos hm hr
  have w := Int.mul_le_mul_of_nonneg_left (le _ hs) (Int.le_of_lt hk)
  rw [← Int.mul_assoc,Int.mul_left_comm k b] at w
  have l := Int.mul_le_mul_of_nonneg_right (show 1≤b by omega) (Int.le_of_lt hs)
  rw [Int.one_mul] at l
  apply Int.le_of_mul_le_mul_left _ pb
  rw [Int.mul_neg];have := t r hr;omega

theorem smaller {d A a b : Int} {w : Feedback} (safe : RealSafe d A w) (pd : 0<d)
    (pb : 0<b) (le : a*d≤A*b) : Handles d a b w := by
  intro x v q h;apply safe x v q
  refine ⟨h.rest,?_,h.compare,h.recursion⟩
  intro j hj
  obtain ⟨l,u⟩ := h.peak j hj
  refine ⟨compareNN pd pb ?_ l,compareNN pd pb ?_ u⟩
  all_goals
    intro s hs
    have z := Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt hs)
    rw [Int.mul_comm a,Int.mul_comm A,Int.mul_assoc,Int.mul_assoc b] at z
    simp only [Int.mul_add,Int.mul_sub,Int.mul_left_comm d b];omega

namespace Design
open Poly
def target (i : Nat) (x : Int) :=
  (2*val x (B i)-val x (M i))*val x cube+val x (B i)
def scale (i : Nat) (x : Int) := val x (B i)*val x cube

theorem endpoints {i : Nat} {x : Int} (hi : i≤3) (hx : 0≤x) :
    Handles (D i x) (target i x) (scale i x) (filter i x).w ∧
    Handles (val x (b4 (i+1)).den) (A i x) (D i x) (fourTaps (i+1) x).w ∧
    (fourTaps (i+1) x).L = (filter i x).L+1 := by
  obtain ⟨b,n,c,lo,up⟩ := interval hi hx
  have g := valid hi hx
  obtain ⟨s,_,eq⟩ := fourBounds (i:=i+1) (by omega) hx
  refine ⟨smaller (Family.realFamily g) g.pd (Int.mul_pos b c) ?_,
    smaller (fourSafe s) s.pd g.pd ?_,?_⟩
  · unfold target scale
    simp only [twice,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc,
      Int.mul_left_comm,Int.mul_comm] at lo ⊢
    omega
  · apply Int.le_of_mul_le_mul_left _ n
    have u := Int.mul_lt_mul_of_pos_left up s.pd
    rw [Int.mul_left_comm _ (val x (M (i+1))),←Int.mul_assoc (val x (M (i+1))),
      Int.mul_comm (val x (M (i+1))),←eq] at u
    simp only [twice,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc,
      Int.mul_left_comm,Int.mul_comm] at u ⊢
    omega
  simp only [fourTaps,filter,taps,L,plus,minus,cval,one,Int.natCast_add,Int.natCast_one]
  omega
example := endpoints (i:=0) (x:=0) (by decide) (by decide)
#print axioms smaller
#print axioms endpoints
end Design
end Sigma
