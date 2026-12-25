import Model
namespace Sigma.Eight
def den : Int := 68362205811547365453288305487375812305673154000000000000000000000000
def peak : Int := 68239118374363847347772447471123447580722422377645148132237657923423
def feedback (v : Int → Int) (j : Int) : Int :=
    68403805668949709008469079485178634500000000000000000000000000000000*v (j-1)
    -51042410969434570188041156139282578125000000000000000000000000000*v (j-2680)
    +9403133165225928484424076344131438757548500000000000000000000000*v (j-10000)
    +4274080210593966812941612728490500000000000000000000000000000000*v (j-10001)
    -6838382661167747856391321441623057819346500000000000000000000000*v (j-20000)
    +4558548743901759334319618937303603621163500000000000000000000000*v (j-30000)
    -3664678781464441946368934907125000000000000000000000000000000000*v (j-37321)
    +1709852890001550178342106675282899238788500000000000000000000000*v (j-40000)

theorem neg (v : Int → Int) (j : Int) :
    feedback (fun i => -v i) j = -feedback v j := by
  unfold feedback; dsimp only; omega

theorem rest (v : Int → Int) (j : Int) (h : ∀ i, i < j → v i = 0) :
    feedback v j = 0 := by
  unfold feedback
  rw [h (j-1) (by omega), h (j-2680) (by omega), h (j-10000) (by omega), h (j-10001) (by omega), h (j-20000) (by omega), h (j-30000) (by omega), h (j-37321) (by omega), h (j-40000) (by omega)]
  decide

-- The raw moments through degree 6, with integer denominators cleared.
def moment (d : Nat) : Int :=
  (68403805668949709008469079485178634500000000000000000000000000000000)*(1:Int)^d +
  (-51042410969434570188041156139282578125000000000000000000000000000)*(2680:Int)^d +
  (9403133165225928484424076344131438757548500000000000000000000000)*(10000:Int)^d +
  (4274080210593966812941612728490500000000000000000000000000000000)*(10001:Int)^d +
  (-6838382661167747856391321441623057819346500000000000000000000000)*(20000:Int)^d +
  (4558548743901759334319618937303603621163500000000000000000000000)*(30000:Int)^d +
  (-3664678781464441946368934907125000000000000000000000000000000000)*(37321:Int)^d +
  (1709852890001550178342106675282899238788500000000000000000000000)*(40000:Int)^d
theorem order : peak*2000000000000000000000000 = den*1996398962387994599879999 ∧ moment 0 = den ∧
    moment 1 = 0 ∧ moment 2 = 0 ∧ moment 3 = 0 ∧ moment 4 = 0 ∧ moment 5 = 0 ∧ moment 6 = 0 := by decide +kernel

theorem bound0 {s v n} (hist : History s v n) :
    feedback v n ≤ (9403133165225928484424076344131438757548500000000000000000000000)*v (n-10000) + (4274080210593966812941612728490500000000000000000000000000000000)*v (n-10001) + (-6838382661167747856391321441623057819346500000000000000000000000)*v (n-20000) + (4558548743901759334319618937303603621163500000000000000000000000)*v (n-30000) + 68460222611590609570781831682900324977363788500000000000000000000000*(s+1) := by
  have h1 := hist (n-1) (by omega)
  have h2680 := hist (n-2680) (by omega)
  have h37321 := hist (n-37321) (by omega)
  have h40000 := hist (n-40000) (by omega)
  unfold feedback
  omega

theorem bound1 {s v n} (hist : History s v n) :
    feedback v (n-10000) ≥ (68403805668949709008469079485178634500000000000000000000000000000000)*v (n-10001) - 81491087421789964800828827173239077561847000000000000000000000000*(s+1) := by
  have h2680 := hist (n-12680) (by omega)
  have h10000 := hist (n-20000) (by omega)
  have h10001 := hist (n-20001) (by omega)
  have h20000 := hist (n-30000) (by omega)
  have h30000 := hist (n-40000) (by omega)
  have h37321 := hist (n-47321) (by omega)
  have h40000 := hist (n-50000) (by omega)
  unfold feedback
  rw [show n-10000-1 = n-10001 by omega, show n-10000-2680 = n-12680 by omega, show n-10000-10000 = n-20000 by omega, show n-10000-10001 = n-20001 by omega, show n-10000-20000 = n-30000 by omega, show n-10000-30000 = n-40000 by omega, show n-10000-37321 = n-47321 by omega, show n-10000-40000 = n-50000 by omega]
  omega

theorem bound2 {s v n} (hist : History s v n) :
    feedback v (n-10000) ≤ (9403133165225928484424076344131438757548500000000000000000000000)*v (n-20000) + (-6838382661167747856391321441623057819346500000000000000000000000)*v (n-30000) + 68469055240545105296929092914566119080984952000000000000000000000000*(s+1) := by
  have h1 := hist (n-10001) (by omega)
  have h2680 := hist (n-12680) (by omega)
  have h10001 := hist (n-20001) (by omega)
  have h30000 := hist (n-40000) (by omega)
  have h37321 := hist (n-47321) (by omega)
  have h40000 := hist (n-50000) (by omega)
  unfold feedback
  rw [show n-10000-1 = n-10001 by omega, show n-10000-2680 = n-12680 by omega, show n-10000-10000 = n-20000 by omega, show n-10000-10001 = n-20001 by omega, show n-10000-20000 = n-30000 by omega, show n-10000-30000 = n-40000 by omega, show n-10000-37321 = n-47321 by omega, show n-10000-40000 = n-50000 by omega]
  omega

set_option maxHeartbeats 2000000 in
theorem localBound : Local den peak feedback := by
  intro s v n hs hist step revStep
  have main := step n
  have h0 := bound0 hist
  have h1 := bound1 hist
  have h2 := bound2 hist
  have a := step (n-10000)
  unfold Step at main a
  dsimp only [den,peak] at main a
  have x10000 := hist (n-10000) (by omega)
  have x10001 := hist (n-10001) (by omega)
  have x20000 := hist (n-20000) (by omega)
  have x30000 := hist (n-30000) (by omega)
  omega

theorem safeAt40000 : Safe den peak feedback :=
  safe (by decide) (by decide) neg rest localBound
#print axioms order
#print axioms safeAt40000
end Sigma.Eight

-- Reports for the remaining results.
#print axioms Sigma.Eight.neg
#print axioms Sigma.Eight.rest
#print axioms Sigma.Eight.bound0
#print axioms Sigma.Eight.bound1
#print axioms Sigma.Eight.bound2
#print axioms Sigma.Eight.localBound
