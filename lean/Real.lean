import Model
namespace Sigma
-- Regular Cauchy names. The rational enclosure at s is
-- [(sample s - 1)/s, (sample s + 1)/s]. Floors suffice.
structure Real where
  sample : Int → Int
  precise : ∀ s r, 0<s → 0<r → r*sample s-r ≤ sample (r*s) ∧ sample (r*s) ≤ r*sample s+r

abbrev Stream := Int → Real
def samples (v : Stream) : Signal := fun j => (v j).sample
def zero : Real := ⟨fun _ => 0,by intros;simp;omega⟩

-- Exact nonnegative limit of f(s)/s, with grids directed by divisibility.
-- For each reciprocal precision 1/k the entire tail of refinements of
-- some grid d lies above -1/k. In particular f need not have a fixed sign.
def NN (f : Int → Int) := ∀ k : Int, 0<k → ∃ d : Int, 0<d ∧
    ∀ r : Int, 0<r → -(d*r) ≤ k*f (d*r)

def EqZero (f : Int → Int) := NN f ∧ NN (fun s => -f s)
def raw (D : Int) (w : Feedback) (x v : Stream) (j s : Int) :=
  D*samples x j s + w (fun i => samples v i s) j
def bitVal (b : Bool) (s : Int) := if b then s else -s

structure Exact (D A : Int) (w : Feedback) (x v : Stream) (q : Int → Bool) : Prop where
  rest : ∀ j, j<0 → v j = zero
  peak : ∀ j, 0≤j → NN (fun s => A*s + D*samples x j s) ∧
                     NN (fun s => A*s - D*samples x j s)
  compare : ∀ j, 0≤j → NN (fun s => bitVal (q j) (raw D w x v j s))
  recursion : ∀ j, 0≤j → EqZero (fun s =>
    raw D w x v j s - D*bitVal (q j) s - D*samples v j s)

def RealSafe (D A : Int) (w : Feedback) :=
  ∀ x v q, Exact D A w x v q → ∀ j,
    NN (fun s => s + samples v j s) ∧ NN (fun s => s - samples v j s)

-- Any two enclosures meet at the intermediate sample on the common grid.
theorem compatible (a : Real) (s t : Int) (hs : 0<s) (ht : 0<t) :
    t*(a.sample s-1) ≤ s*(a.sample t+1) := by
  have h := (a.precise s t hs ht).1
  rw [Int.mul_comm t s] at h
  have := (a.precise t s ht hs).2
  rw [Int.mul_sub,Int.mul_add,Int.mul_one,Int.mul_one];omega

theorem roundNN {f : Int → Int} {B s : Int} (h : NN f) (hs : 0<s)
    (reg : ∀ r : Int, 0<r → f (r*s) ≤ r*(f s + B)) : -B ≤ f s := by
  obtain ⟨d,hd,b⟩ := h (s+1) (by omega)
  have le := Int.le_trans (b s hs) (Int.mul_le_mul_of_nonneg_left (reg d hd) (by omega))
  rw [← Int.mul_assoc,Int.mul_comm (s+1),Int.mul_assoc,← Int.mul_neg] at le
  have z := Int.le_of_mul_le_mul_left le hd
  apply Classical.byContradiction;intro bad
  have w := Int.mul_le_mul_of_nonneg_left (show f s+B ≤ -1 by omega) (show 0≤s+1 by omega)
  rw [Int.mul_neg,Int.mul_one] at w;omega

theorem nnBound {f : Int → Int} {B : Int} (hb : 0<B)
    (h : ∀ s, 0<s → -B ≤ f s) : NN f := by
  intro k hk
  refine ⟨k*B,Int.mul_pos hk hb,?_⟩
  intro r hr
  have z := Int.mul_le_mul_of_nonneg_left (h (k*B*r) (Int.mul_pos (Int.mul_pos hk hb) hr))
    (Int.le_of_lt hk)
  rw [Int.mul_neg] at z
  have t := Int.mul_le_mul_of_nonneg_left (show 1≤r by omega) (Int.le_of_lt (Int.mul_pos hk hb))
  rw [Int.mul_one] at t;omega

def Controlled (D : Int) (w : Feedback) :=
  ∀ (a b : Int → Int) (r j : Int), 0<r →
    (∀ i, r*a i-r ≤ b i ∧ b i ≤ r*a i+r) →
    r*w a j - r*(2*D) ≤ w b j ∧ w b j ≤ r*w a j + r*(2*D)


theorem scaled {D : Int} (pd : 0<D) (v : Stream) (j s r : Int) (hs : 0<s) (hr : 0<r) :
    r*(D*samples v j s)-r*D ≤ D*samples v j (r*s) ∧
    D*samples v j (r*s) ≤ r*(D*samples v j s)+r*D := by
  obtain ⟨l,u⟩ := (v j).precise s r hs hr
  have lo := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt pd)
  have hi := Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt pd)
  rw [Int.mul_sub,Int.mul_left_comm D r,Int.mul_comm D r] at lo
  rw [Int.mul_add,Int.mul_left_comm D r,Int.mul_comm D r] at hi
  exact ⟨lo,hi⟩

theorem toRun {D A : Int} {w : Feedback} {x v : Stream} {q : Int → Bool}
    (pd : 0<D) (ctrl : Controlled D w) (h : Exact D A w x v q) :
    Run D A w (samples x) (samples v) q := by
  refine ⟨fun j => (v j).precise,?_,?_,?_⟩
  · intro j hj s;unfold samples;rw [h.rest j hj];rfl
  · intro j s hj hs
    obtain ⟨l,u⟩ := h.peak j hj
    have lo := roundNN (B:=D) l hs (by
      intro r hr
      rw [Int.mul_add,Int.mul_add,Int.mul_left_comm A r]
      have := scaled pd x j s r hs hr;omega)
    have hi := roundNN (B:=D) u hs (by
      intro r hr
      rw [Int.mul_add,Int.mul_sub,Int.mul_left_comm A r]
      have := scaled pd x j s r hs hr;omega)
    rw [Int.neg_mul];omega
  intro j s hj hs
  have rr (r) (hr : 0<r) :
      r*raw D w x v j s - 2*(r*D)-r*D ≤ raw D w x v j (r*s) ∧
      raw D w x v j (r*s) ≤ r*raw D w x v j s + 2*(r*D)+r*D := by
    have a := scaled pd x j s r hs hr
    have b := ctrl (fun i => samples v i s) (fun i => samples v i (r*s)) r j hr
      (fun i => (v i).precise s r hs hr)
    rw [Int.mul_left_comm r 2] at b
    unfold raw;rw [Int.mul_add];omega
  have cmp := roundNN (B:=3*D) (h.compare j hj) hs (by
    intro r hr;have := rr r hr
    rw [Int.mul_add,Int.mul_left_comm r 3]
    cases q j <;> simp [bitVal,Int.mul_neg] <;> omega)
  let diff := fun t => raw D w x v j t - D*bitVal (q j) t - D*samples v j t
  have dc (r) (hr : 0<r) :
      r*diff s-r*(4*D) ≤ diff (r*s) ∧ diff (r*s) ≤ r*diff s+r*(4*D) := by
    have a := rr r hr
    have b := scaled pd v j s r hs hr
    have bit : D*bitVal (q j) (r*s) = r*(D*bitVal (q j) s) := by
      cases q j <;> simp [bitVal,Int.mul_neg,Int.mul_left_comm D r]
    dsimp only [diff]
    rw [Int.mul_sub,Int.mul_sub,bit,Int.mul_left_comm r 4];omega
  have lo := roundNN (f:=diff) (B:=4*D) (h.recursion j hj).1 hs
    (fun r hr => by rw [Int.mul_add];exact (dc r hr).2)
  have hi := roundNN (f:=fun t => -diff t) (B:=4*D) (h.recursion j hj).2 hs
    (by intro r hr;dsimp only;rw [Int.mul_add,Int.mul_neg];have := dc r hr;omega)
  dsimp only [diff,raw,bitVal] at lo hi cmp ⊢
  cases e : q j <;> simp only [e,Bool.false_eq_true,if_false,if_true,Int.mul_neg] at cmp lo hi ⊢ <;> omega

theorem transfer {D A : Int} {w : Feedback} (pd : 0<D) (ctrl : Controlled D w)
    (safe : Safe D A w) : RealSafe D A w := by
  intro x v q h j
  have b := safe _ _ _ (toRun pd ctrl h) j
  constructor <;> apply nnBound (B:=1) (by decide) <;> intro s hs <;>
    dsimp only <;> have := b s hs <;> omega
#print axioms compatible
#print axioms roundNN
#print axioms toRun
#print axioms transfer
end Sigma
