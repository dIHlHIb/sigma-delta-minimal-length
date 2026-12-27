import Real
namespace Sigma.Family
structure Filter where
  b : Int
  f : Int
  L : Int
  c : Int
  p : Int
  s : Int
  u : Int
  v : Int
namespace Filter
def H (h : Filter) := h.c+h.p+h.s+h.u+h.v
def w (h : Filter) (x : Int → Int) (j : Int) :=
  h.c*x (j-1) - h.p*x (j-h.b) - h.s*x (j-h.b-1) + h.u*x (j-h.f) - h.v*x (j-h.L)
def E (h : Filter) (t : Int) (x : Int → Int) (j : Int) := h.H*t - h.w x j
def T (h : Filter) := if h.f=3*h.b then h.p else h.s
end Filter
open Filter
structure Good (h : Filter) (D A : Int) : Prop where
  pd : 0<D
  pa : 0≤A
  b : 1<h.b
  f : h.f=3*h.b ∨ h.f=3*h.b+1
  L : h.f<h.L
  c : D<h.c
  p : 0<h.p
  s : 0<h.s
  u : 0<h.u
  v : 0<h.v
  norm : h.H ≤ 2*D
  first : h.c*((h.p+D)*(A+h.H-2*D)) ≤ h.s*(h.p*(2*h.c-h.H-A))
  second : h.u*((h.p*(h.p+D)+D*D)*(A+h.H-2*D)) +
    h.T*(h.p*(h.p*(A+h.H-2*D))) ≤ h.T*(h.u*(h.p*(h.p*2)))

variable {h : Filter} {D A : Int}
theorem neg (h : Filter) (x : Int → Int) (j) :
    h.w (fun i => -x i) j = -h.w x j := by
  simp only [w,Int.mul_neg];omega
theorem gaps (g : Good h D A) {t n : Int} {x : Int → Int}
    (hist : ∀ i, i<n → -t ≤ x i ∧ x i≤t)
    (j : Int) (hj : j≤n) :
    h.c*(t-x (j-1)) ≤ h.E t x j ∧ h.p*(t+x (j-h.b)) ≤ h.E t x j ∧
    h.s*(t+x (j-h.b-1)) ≤ h.E t x j ∧ h.u*(t-x (j-h.f)) ≤ h.E t x j ∧
    h.T*(t+x (j-(h.f-2*h.b))) ≤ h.E t x j := by
  have hd := g.pd;have hb := g.b;have hf := g.f;have hl := g.L;have hc := g.c
  have a := Int.mul_nonneg (show 0≤h.c by omega)
    (show 0≤t-x (j-1) by have := hist (j-1) (by omega);omega)
  have b := Int.mul_nonneg (Int.le_of_lt g.p)
    (show 0≤t+x (j-h.b) by have := hist (j-h.b) (by omega);omega)
  have c := Int.mul_nonneg (Int.le_of_lt g.s)
    (show 0≤t+x (j-h.b-1) by have := hist (j-h.b-1) (by omega);omega)
  have d := Int.mul_nonneg (Int.le_of_lt g.u)
    (show 0≤t-x (j-h.f) by have := hist (j-h.f) (by omega);omega)
  have e := Int.mul_nonneg (Int.le_of_lt g.v)
    (show 0≤t+x (j-h.L) by have := hist (j-h.L) (by omega);omega)
  unfold E H w T
  simp only [Int.add_mul,Int.mul_sub,Int.mul_add] at *
  split
  · rw [show j-(h.f-2*h.b)=j-h.b by omega];omega
  rw [show j-(h.f-2*h.b)=j-h.b-1 by omega];omega

theorem bottom (g : Good h D A) {t n : Int} {x : Int → Int}
    (hist : ∀ i, i<n → -t ≤ x i ∧ x i≤t)
    (j : Int) (hj : j≤n) :
    2*h.c*t - h.H*t - h.c*(t-x (j-1)) ≤ h.w x j := by
  have a := (gaps g (x:=fun i => -x i) (t:=t) (n:=n) (by
    intro i hi;have := hist i hi;dsimp;omega) j hj).1
  unfold E at a;rw [neg] at a
  rw [Int.mul_sub,Int.mul_neg] at a
  rw [Int.mul_sub,Int.mul_assoc];omega

def gain (h : Filter) (D A t : Int) := (A+h.H-2*D)*t
theorem budget (g : Good h D A) : h.p≤D ∧ h.s≤D := by
  have a := g.norm;unfold H at a
  have := g.c;have := g.s;have := g.p;have := g.u;have := g.v;omega

theorem back (g : Good h D A) {m n : Int} {x : Int → Int}
    (hist : History m x n) (hm : 0<m)
    (j : Int) (hj : j≤n)
    (bit : Step D A m h.w (fun i => -x i) (j-h.b))
    (small : h.p*(h.E (m+1) x j + 10*D) < (h.p+D)*gain h D A (m+1)) :
    h.p*h.E (m+1) (fun i => -x i) (j-h.b) ≤
      h.p*gain h D A (m+1) + D*h.E (m+1) x j + h.p*(7*D) := by
  let t := m+1
  let y := fun i => -x i
  let k := j-h.b
  let d := t-y (k-1)
  have hb := g.b;have pd := g.pd;have pc := g.c;have pa := g.pa
  have hp := g.p;have hs := g.s
  have hst (i) (hi : i<n) : -t ≤ x i ∧ x i ≤ t := by
    have := hist i hi;dsimp [t];omega
  obtain ⟨_,l,r,_⟩ := gaps g hst j hj
  have rd : h.s*d ≤ h.E t x j := by
    unfold d y k;rw [Int.sub_neg];exact r
  have gap : h.c*d+6*D < (2*h.c-h.H-A)*t := by
    have a := Int.mul_le_mul_of_nonneg_right g.first (show 0≤t by unfold t;omega)
    simp only [Int.mul_assoc] at a
    have b := Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_left small
      (show 0<h.c by omega)) a
    have sc := (budget g).2
    have aux : h.s*(6*D) ≤ h.c*(10*D) := by
      have z := Int.mul_le_mul_of_nonneg_right (show h.s ≤ h.c by omega)
        (show 0 ≤ 6*D by omega)
      have y0 := Int.mul_le_mul_of_nonneg_left (show 6*D≤10*D by omega)
        (show 0≤h.c by omega)
      exact Int.le_trans z y0
    have dd := Int.mul_le_mul_of_nonneg_left rd (show 0≤h.c by omega)
    have e : h.s*(h.c*d+6*D) ≤ h.c*(h.E t x j+10*D) := by
      rw [Int.mul_add,Int.mul_add,Int.mul_left_comm h.s h.c];omega
    have w := Int.mul_le_mul_of_nonneg_left e (Int.le_of_lt hp)
    rw [Int.mul_left_comm h.p h.s,Int.mul_left_comm h.p h.c] at w
    exact Int.lt_of_mul_lt_mul_left (Int.lt_of_mul_lt_mul_left (Int.lt_of_le_of_lt w b)
      (Int.le_of_lt hs)) (Int.le_of_lt hp)
  have low := bottom g (x:=y) (t:=t) (n:=n)
    (by intro i hi; have := hst i hi;unfold y;omega) k (by unfold k;omega)
  have big : A*m+6*D < h.w y k := by
    rw [Int.sub_mul,Int.sub_mul] at gap
    change 2*h.c*t-h.H*t-h.c*d ≤ h.w y k at low
    have et : A*t = A*m+A := by unfold t;rw [Int.mul_add,Int.mul_one]
    omega
  have step : D*y k ≤ A*m+h.w y k-D*m+6*D := bit.resolve_right (fun e =>
    (Int.not_le_of_gt big) e.2)
  have up : h.E t y k ≤ gain h D A t + D*(t-y k)+7*D := by
    unfold E gain
    rw [Int.sub_mul,Int.add_mul,Int.mul_assoc,Int.mul_sub]
    unfold t
    rw [Int.mul_add A,Int.mul_add D,Int.mul_one,Int.mul_one];omega
  have v := Int.mul_le_mul_of_nonneg_left up (Int.le_of_lt hp)
  rw [Int.mul_add,Int.mul_add,Int.mul_left_comm h.p D] at v
  have e : h.p*(t-y k) ≤ h.E t x j := by unfold y k;rw [Int.sub_neg];exact l
  have z := Int.mul_le_mul_of_nonneg_left e (Int.le_of_lt pd)
  change h.p*h.E t y k ≤ h.p*gain h D A t + D*h.E t x j + h.p*(7*D)
  omega

theorem twoSteps {p D G e a b : Int} (hp : 0<p) (pd : 0<D) (bd : p≤D)
    (lo : e+20*D<G)
    (step : p*a ≤ p*G + D*e + p*(7*D))
    (next : p*(a+10*D)<(p+D)*G → p*b ≤ p*G+D*a+p*(7*D)) :
    p*(p*b) < (p*(p+D)+D*D)*G := by
  have x := Int.mul_lt_mul_of_pos_left lo pd
  have y := Int.mul_le_mul_of_nonneg_right bd (show 0≤D by omega)
  rw [Int.mul_add,Int.mul_left_comm D 20] at x
  rw [Int.mul_left_comm p 7] at step
  have pos := Int.mul_pos hp pd
  have z : p*(a+10*D)<(p+D)*G := by
    rw [Int.mul_add,Int.add_mul,Int.mul_left_comm p 10];clear next;omega
  have u := Int.mul_le_mul_of_nonneg_left (next z) (Int.le_of_lt hp)
  rw [Int.mul_add,Int.mul_add,Int.mul_left_comm p D a,Int.mul_left_comm p 7,
    Int.mul_left_comm p 7] at u
  clear next
  have f := Int.mul_lt_mul_of_pos_left z pd
  rw [Int.mul_add,Int.mul_left_comm p 10,Int.mul_add,Int.mul_left_comm D 10,
    Int.add_mul,Int.mul_add,Int.mul_left_comm D p G] at f
  have pp := Int.mul_pos hp pos
  have h := Int.mul_le_mul_of_nonneg_right bd (show 0≤p*D from Int.mul_nonneg
    (Int.le_of_lt hp) (Int.le_of_lt pd))
  rw [Int.add_mul,Int.mul_assoc,Int.add_mul,Int.mul_add,Int.mul_assoc D D]
  omega

theorem clash (g : Good h D A) {t v e b : Int} (ht : 0<t)
    (lo : e < gain h D A t) (first : h.u*(t-v)≤e)
    (last : h.T*(t+v)≤b)
    (hi : h.p*(h.p*b) < (h.p*(h.p+D)+D*D)*gain h D A t) : False := by
  have hp := g.p;have hu := g.u;have hT : 0<h.T := by unfold T;split;exact hp;exact g.s
  have x := Int.mul_lt_mul_of_pos_left (Int.mul_lt_mul_of_pos_left
    (Int.mul_lt_mul_of_pos_left (Int.lt_of_le_of_lt first lo) hp) hp) hT
  have y := Int.mul_lt_mul_of_pos_left
    (Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul_of_nonneg_left last (Int.le_of_lt hp)) (Int.le_of_lt hp)) hi) hu
  have z := Int.mul_le_mul_of_nonneg_right g.second (Int.le_of_lt ht)
  rw [Int.add_mul] at z
  simp only [Int.mul_assoc] at z
  rw [Int.mul_left_comm h.p h.u,Int.mul_left_comm h.p h.u,Int.mul_sub,
    Int.mul_sub,Int.mul_sub,Int.mul_sub] at x
  rw [Int.mul_left_comm h.p h.T,Int.mul_left_comm h.p h.T,Int.mul_left_comm h.u h.T,
    Int.mul_add,Int.mul_add,Int.mul_add,Int.mul_add] at y
  rw [Int.mul_left_comm h.p 2,Int.mul_left_comm h.p 2,Int.mul_left_comm h.u 2,
    Int.mul_left_comm h.T 2] at z
  unfold gain at x y
  omega

theorem localBound (g : Good h D A) : Local D A h.w := by
  intro m x n hm hist step rev
  have hp := g.p;have pd := g.pd;have pa := g.pa;have hb := g.b
  apply Classical.byContradiction;intro bad
  let t := m+1
  let G := gain h D A t
  let y := fun i => -x i
  let k := n-h.b
  let l := k-h.b
  have lo : h.E t x n + 20*D < G := by
    have w := (step n).resolve_right (fun e => bad (by have := e.1;omega))
    have big := Int.mul_lt_mul_of_pos_left (show m+100000000000<x n by omega) pd
    rw [Int.mul_add,Int.mul_comm D 100000000000] at big
    unfold G gain E t
    rw [Int.sub_mul,Int.add_mul,Int.mul_assoc,Int.mul_add A,Int.mul_add D,Int.mul_one,Int.mul_one]
    omega
  have hst (i) (hi : i<n) : -t ≤ x i ∧ x i ≤ t := by
    have := hist i hi;dsimp [t];omega
  have first := (gaps g hst n (Int.le_refl _)).2.2.2.1
  have ge : 0<G := by
    have := Int.mul_nonneg (Int.le_of_lt g.u)
      (show 0≤t-x (n-h.f) by have := hst (n-h.f) (by have := g.f;omega);omega)
    omega
  have start : h.p*(h.E t x n+10*D) < (h.p+D)*G := by
    have := Int.mul_lt_mul_of_pos_left (show h.E t x n+10*D<G by omega) hp
    have := Int.mul_pos pd ge
    rw [Int.add_mul];omega
  have a := back g hist (by omega) n (Int.le_refl _) (rev _) start
  have yr : History m y n := by
    intro i hi;have := hist i hi;unfold y;omega
  have next := back g yr (by omega) k (by unfold k;omega) (by
    simp only [y,Int.neg_neg];exact step _)
  simp only [y,Int.neg_neg] at next
  have hi := twoSteps hp pd (budget g).1 lo a next
  have last := (gaps g hst l (by unfold l k;omega)).2.2.2.2
  rw [show l-(h.f-2*h.b) = n-h.f by unfold l k;omega] at last
  exact clash g (show 0<t by unfold t;omega) (show h.E t x n<G by omega) first last hi

theorem safeFamily (g : Good h D A) : Safe D A h.w := by
  apply safe g.pd g.pa (neg h) _ (localBound g)
  intro x j pre
  have := g.b;have := g.f;have := g.L
  unfold w
  rw [pre _ (show j-1<j by omega),pre (j-h.b) (by omega),pre (j-h.b-1) (by omega),
    pre (j-h.f) (by omega),pre (j-h.L) (by omega)]
  simp

theorem control (g : Good h D A) : Controlled D h.w := by
  intro a b r j hr e
  have part (k i : Int) (hk : 0<k) :
      r*(k*a i)-r*k ≤ k*b i ∧ k*b i ≤ r*(k*a i)+r*k := by
    have u := Int.mul_le_mul_of_nonneg_left (e i).2 (Int.le_of_lt hk)
    have l := Int.mul_le_mul_of_nonneg_left (e i).1 (Int.le_of_lt hk)
    rw [Int.mul_add,Int.mul_left_comm k r,Int.mul_comm k r] at u
    rw [Int.mul_sub,Int.mul_left_comm k r,Int.mul_comm k r] at l
    exact ⟨l,u⟩
  have x := part h.c (j-1) (Int.lt_trans g.pd g.c)
  have y := part h.p (j-h.b) g.p
  have z := part h.s (j-h.b-1) g.s
  have m := part h.u (j-h.f) g.u
  have n := part h.v (j-h.L) g.v
  have bound := Int.mul_le_mul_of_nonneg_left g.norm (Int.le_of_lt hr)
  simp only [H,Int.mul_add] at bound
  simp only [w,Int.mul_add,Int.mul_sub];omega

theorem realFamily (g : Good h D A) : RealSafe D A h.w :=
  transfer g.pd (control g) (safeFamily g)
#print axioms back
#print axioms clash
#print axioms localBound
#print axioms safeFamily
#print axioms realFamily
end Sigma.Family
