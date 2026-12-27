import Delays
import Signals
namespace Sigma.Design
open Family Poly

theorem room {i : Nat} (hi : i≤3) {x : Int} (hx : 0≤x) :
    (filter i x).H ≤ 2*A i x := by
  have q : check (4*W i-3*H i)=true := by
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel
  have h : 0<4*val x (W i)-3*val x (H i) := checked q hx
  obtain ⟨p,d,_⟩ := (tables hi).2 (chooseSecond i x)
  have n : 0<bonus i x := checked p hx
  have r : 0<ratio i x := checked d hx
  have g := Int.mul_pos h r
  have eq : (filter i x).H = val x (H i)*ratio i x := by
    simp only [filter,Filter.H,taps,H,plus,Int.add_mul]
  rw [eq];unfold A peak
  rw [Int.sub_mul,Int.mul_assoc] 
  rw [Int.sub_mul,Int.mul_assoc,Int.mul_assoc 3] at g;omega

theorem exampleRun {h : Filter} {D A : Int} (g : Good h D A) (ha : h.H≤2*A) :
    Exact D A h.w (drive D h.w g.pd) half bits := by
  apply Sigma.running
  · intro x j r;unfold Filter.w
    simp only [Int.add_mul,Int.sub_mul,Int.mul_assoc]
  intro j hj
  have scale (p i : Int) (hp : 0<p) : -p≤p*z i ∧ p*z i≤p := by
    have l := Int.mul_le_mul_of_nonneg_left (zRange i).1 (Int.le_of_lt hp)
    have u := Int.mul_le_mul_of_nonneg_left (zRange i).2 (Int.le_of_lt hp)
    rw [Int.mul_neg,Int.mul_one] at l
    rw [Int.mul_one] at u;omega
  have lead : -h.c ≤ D*z j+h.c*z (j-1) ∧ D*z j+h.c*z (j-1) ≤ h.c := by
    have := g.pd;have := g.c
    unfold z
    repeat' first | split | (simp only [Int.mul_zero,Int.mul_neg,Int.mul_one];omega)
  have b := scale _ (j-h.b) g.p
  have s := scale _ (j-h.b-1) g.s
  have u := scale _ (j-h.f) g.u
  have v := scale _ (j-h.L) g.v
  unfold Filter.H at ha;unfold Filter.w;rw [Int.neg_mul];omega

theorem witness {i : Nat} {x : Int} (hi : i≤3) (hx : 0≤x) :
    Exact (D i x) (A i x) (filter i x).w
      (drive (D i x) (filter i x).w (valid hi hx).pd) half bits :=
  exampleRun (valid hi hx) (room hi hx)
#print axioms witness
end Sigma.Design
