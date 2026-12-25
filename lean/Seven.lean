import Model
namespace Sigma.Seven
def den : Int := 371231067939777524523472386545106000000000000000000000000
def peak : Int := 370562659420579489068954261233473000544122287284900367447
def feedback (v : Int → Int) (j : Int) : Int :=
    371456912261633709351037214878853091120000000000000000000*v (j-1)
    -277139778246058549692209509243060000000000000000000000*v (j-2681)
    +74297265853042352075283992661968880000000000000000000*v (j-10001)
    -37147996382368269351340029238451395722000000000000000*v (j-20002)
    +24769057412567701845251173326225318444000000000000000*v (j-30002)
    -19909293299908905175589891625745250000000000000000000*v (j-37322)
    +9286422806540842733775930371971327278000000000000000*v (j-40002)

theorem neg (v : Int → Int) (j : Int) :
    feedback (fun i => -v i) j = -feedback v j := by
  unfold feedback; dsimp only; omega

theorem rest (v : Int → Int) (j : Int) (h : ∀ i, i < j → v i = 0) :
    feedback v j = 0 := by
  unfold feedback
  rw [h (j-1) (by omega), h (j-2681) (by omega), h (j-10001) (by omega), h (j-20002) (by omega), h (j-30002) (by omega), h (j-37322) (by omega), h (j-40002) (by omega)]
  decide

-- The raw moments through degree 6, with integer denominators cleared.
def moment (d : Nat) : Int :=
  (371456912261633709351037214878853091120000000000000000000)*(1:Int)^d +
  (-277139778246058549692209509243060000000000000000000000)*(2681:Int)^d +
  (74297265853042352075283992661968880000000000000000000)*(10001:Int)^d +
  (-37147996382368269351340029238451395722000000000000000)*(20002:Int)^d +
  (24769057412567701845251173326225318444000000000000000)*(30002:Int)^d +
  (-19909293299908905175589891625745250000000000000000000)*(37322:Int)^d +
  (9286422806540842733775930371971327278000000000000000)*(40002:Int)^d
theorem order : peak*2000000000000000000000000 = den*1996398962387994599879999 ∧ moment 0 = den ∧
    moment 1 = 0 ∧ moment 2 = 0 ∧ moment 3 = 0 ∧ moment 4 = 0 ∧ moment 5 = 0 ∧ moment 6 = 0 := by decide +kernel

theorem localBound : Local den peak feedback := by
  intro s v n hs hist step _
  have main := step n
  unfold Step at main
  dsimp only [den,peak,feedback] at main
  have x1 := hist (n-1) (by omega)
  have x2681 := hist (n-2681) (by omega)
  have x10001 := hist (n-10001) (by omega)
  have x20002 := hist (n-20002) (by omega)
  have x30002 := hist (n-30002) (by omega)
  have x37322 := hist (n-37322) (by omega)
  have x40002 := hist (n-40002) (by omega)
  omega

theorem safeAt40002 : Safe den peak feedback :=
  safe (by decide) (by decide) neg rest localBound
#print axioms order
#print axioms safeAt40002
end Sigma.Seven

-- Reports for the remaining results.
#print axioms Sigma.Seven.neg
#print axioms Sigma.Seven.rest
#print axioms Sigma.Seven.localBound
