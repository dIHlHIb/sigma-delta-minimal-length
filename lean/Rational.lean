import Real
namespace Sigma
theorem divBounds (n d : Int) (hd : 0<d) : d*(n/d) ≤ n ∧ n < d*(n/d)+d := by
  have := Int.ediv_add_emod n d
  have := Int.emod_nonneg n (by omega : d≠0)
  have := Int.emod_lt_of_pos n hd
  omega
def frac (n d : Int) (hd : 0<d) : Real where
  sample := fun s => n*s/d
  precise := by
    intro s r hs hr
    obtain ⟨lo,hi⟩ := divBounds (n*s) d hd
    have l := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt hr)
    have u := Int.mul_lt_mul_of_pos_left hi hr
    rw [Int.mul_left_comm r d,Int.mul_left_comm r n] at l
    rw [Int.mul_add,Int.mul_left_comm r d,Int.mul_left_comm r n,Int.mul_comm r d] at u
    have := divBounds (n*(r*s)) d hd
    constructor
    · apply Int.le_of_mul_le_mul_left _ hd
      rw [Int.mul_sub];have := Int.mul_le_mul_of_nonneg_left (show 1≤r by omega) (Int.le_of_lt hd)
      rw [Int.mul_one] at this;omega
    apply Int.le_of_mul_le_mul_left _ hd
    rw [Int.mul_add];omega

theorem aligned (n d r : Int) (hd : 0<d) : (frac n d hd).sample (d*r)=n*r := by
  change n*(d*r)/d = _
  rw [Int.mul_left_comm n d,Int.mul_ediv_cancel_left _ (by omega)]

theorem grid {f : Int → Int} {d : Int} (hd : 0<d) (h : ∀ r, 0<r → 0 ≤ f (d*r)) :
    NN f := by
  intro k hk;refine ⟨d,hd,?_⟩
  intro r hr
  have := Int.mul_nonneg (Int.le_of_lt hk) (h r hr)
  have := Int.mul_pos hd hr
  omega

def bits (i : Int) := i%2 == 0
def z (i : Int) : Int := if i<0 then 0 else if i%2=0 then -1 else 1
def half : Stream := fun i => if i<0 then zero else frac (z i) 2 (by decide)
def drive (D : Int) (w : Feedback) (hD : 0<D) : Stream :=
  fun i => frac (-D*z i-w z i) (2*D) (by omega)
def Homogeneous (w : Feedback) :=
  ∀ v j r, w (fun i => v i*r) j = w v j*r

theorem running {D A : Int} {w : Feedback} (pd : 0<D) (hom : Homogeneous w)
    (bound : ∀ j, 0≤j → -(2*A) ≤ -D*z j-w z j ∧ -D*z j-w z j ≤ 2*A) :
    Exact D A w (drive D w pd) half bits := by
  have hd : 0<2*D := by omega
  have hv (i r : Int) : samples half i (2*D*r)=z i*(D*r) := by
    by_cases hi : i<0
    · simp [samples,half,hi,zero,z]
    simp only [samples,half,if_neg hi,Int.mul_assoc,aligned]
  have hx (i r : Int) : samples (drive D w pd) i (2*D*r)=(-D*z i-w z i)*r := aligned .. 
  have hr (j r : Int) : raw D w (drive D w pd) half j (2*D*r) = -(D*(z j*(D*r))) := by
    unfold raw;rw [hx,show (fun i => samples half i (2*D*r)) = (fun i => z i*(D*r)) from
      funext (fun i => hv i r),hom,Int.sub_mul,Int.mul_sub,Int.mul_left_comm (w z j) D,
      Int.sub_add_cancel,Int.neg_mul,Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_left_comm D (z j)]
  have e (j r : Int) (hj : 0≤j) :
      raw D w (drive D w pd) half j (2*D*r) - D*bitVal (bits j) (2*D*r) -
      D*samples half j (2*D*r)=0 := by
    rw [hr,hv,Int.mul_assoc 2]
    by_cases b : j%2=0 <;> simp [bitVal,bits,z,b,show ¬j<0 by omega,Int.mul_neg,
      Int.mul_left_comm D 2] <;> omega
  refine ⟨fun j hj => if_pos hj,?_,?_,?_⟩
  · intro j hj
    obtain ⟨l,u⟩ := bound j hj
    have eq (r) : A*(2*D*r) = D*(2*A*r) := by
      rw [Int.mul_assoc,Int.mul_assoc,Int.mul_left_comm A 2,Int.mul_left_comm D 2,
        Int.mul_left_comm A D]
    constructor <;> apply grid hd <;> intro r rr <;> dsimp only <;> rw [eq,hx]
    · have h := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right l
        (Int.le_of_lt rr)) (Int.le_of_lt pd)
      rw [Int.neg_mul,Int.mul_neg] at h;omega
    have := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right u
      (Int.le_of_lt rr)) (Int.le_of_lt pd)
    omega
  · intro j hj;apply grid hd;intro r rr;dsimp only;rw [hr]
    have := Int.mul_pos pd (Int.mul_pos pd rr)
    by_cases b : j%2=0 <;> simp [bitVal,bits,z,b,show ¬j<0 by omega,Int.mul_neg] <;> omega
  intro j hj
  constructor <;> apply grid hd <;> intro r rr <;> simp only [e j r hj] <;> omega
#print axioms running
end Sigma
