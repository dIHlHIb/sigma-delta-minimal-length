import Rational
import Five
import Seven
import Eight
namespace Sigma

theorem zRange (i : Int) : -1 ≤ z i ∧ z i ≤ 1 := by
  unfold z;split <;> try split
  all_goals omega

namespace Five
theorem controlled : Controlled den feedback := by
  intro a b r j hr h
  have h1 := h (j-1)
  have h20 := h (j-20)
  have h21 := h (j-21)
  have h60 := h (j-60)
  have h79 := h (j-79)
  unfold feedback den
  simp only [Int.mul_add,Int.mul_sub,Int.mul_left_comm r] 
  omega

theorem real79 : RealSafe den peak feedback :=
  transfer (by decide) controlled safeAt79

theorem example79Real : Exact den peak feedback (drive den feedback (by decide)) half bits := by
  apply Sigma.running
  · intro v j r;unfold feedback
    simp only [Int.add_mul,Int.sub_mul,Int.mul_assoc]
  intro j hj
  have h0 := zRange j
  have h1 := zRange (j-1)
  have h20 := zRange (j-20)
  have h21 := zRange (j-21)
  have h60 := zRange (j-60)
  have h79 := zRange (j-79)
  have lead : -1 ≤ z j+z (j-1) ∧ z j+z (j-1) ≤ 1 := by
    unfold z;repeat' first | split | omega
  unfold den feedback peak;omega
#print axioms controlled
#print axioms real79
#print axioms example79Real
end Five

namespace Seven
theorem controlled : Controlled den feedback := by
  intro a b r j hr h
  have h1 := h (j-1)
  have h2681 := h (j-2681)
  have h10001 := h (j-10001)
  have h20002 := h (j-20002)
  have h30002 := h (j-30002)
  have h37322 := h (j-37322)
  have h40002 := h (j-40002)
  unfold feedback den
  simp only [Int.mul_add,Int.mul_sub,Int.mul_left_comm r] 
  omega

theorem real40002 : RealSafe den peak feedback :=
  transfer (by decide) controlled safeAt40002

theorem example40002Real : Exact den peak feedback (drive den feedback (by decide)) half bits := by
  apply Sigma.running
  · intro v j r;unfold feedback
    simp only [Int.add_mul,Int.sub_mul,Int.mul_assoc]
  intro j hj
  have h0 := zRange j
  have h1 := zRange (j-1)
  have h2681 := zRange (j-2681)
  have h10001 := zRange (j-10001)
  have h20002 := zRange (j-20002)
  have h30002 := zRange (j-30002)
  have h37322 := zRange (j-37322)
  have h40002 := zRange (j-40002)
  have lead : -1 ≤ z j+z (j-1) ∧ z j+z (j-1) ≤ 1 := by
    unfold z;repeat' first | split | omega
  unfold den feedback peak;omega
#print axioms controlled
#print axioms real40002
#print axioms example40002Real
end Seven

namespace Eight
theorem controlled : Controlled den feedback := by
  intro a b r j hr h
  have h1 := h (j-1)
  have h2680 := h (j-2680)
  have h10000 := h (j-10000)
  have h10001 := h (j-10001)
  have h20000 := h (j-20000)
  have h30000 := h (j-30000)
  have h37321 := h (j-37321)
  have h40000 := h (j-40000)
  unfold feedback den
  simp only [Int.mul_add,Int.mul_sub,Int.mul_left_comm r] 
  omega

theorem real40000 : RealSafe den peak feedback :=
  transfer (by decide) controlled safeAt40000

theorem example40000Real : Exact den peak feedback (drive den feedback (by decide)) half bits := by
  apply Sigma.running
  · intro v j r;unfold feedback
    simp only [Int.add_mul,Int.sub_mul,Int.mul_assoc]
  intro j hj
  have h0 := zRange j
  have h1 := zRange (j-1)
  have h2680 := zRange (j-2680)
  have h10000 := zRange (j-10000)
  have h10001 := zRange (j-10001)
  have h20000 := zRange (j-20000)
  have h30000 := zRange (j-30000)
  have h37321 := zRange (j-37321)
  have h40000 := zRange (j-40000)
  have lead : -1 ≤ z j+z (j-1) ∧ z j+z (j-1) ≤ 1 := by
    unfold z;repeat' first | split | omega
  unfold den feedback peak;omega
#print axioms controlled
#print axioms real40000
#print axioms example40000Real
end Eight
end Sigma
