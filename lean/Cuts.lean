import Rational
namespace Sigma

-- A lower Dedekind cut with a closed lower side. Only positive denominators
-- are read. Openness of the upper side uses steps of size 1/(k*b).
structure Cut where
  mem : Int → Int → Prop
  bounds : ∃ p q, mem p 1 ∧ ¬mem q 1
  down : ∀ {a b p q}, 0<b → 0<q → a*q ≤ p*b → mem p q → mem a b
  openAbove : ∀ {a b}, 0<b → ¬mem a b → ∃ k, 0<k ∧ ¬mem (k*a-1) (k*b)

namespace Cut
variable (c : Cut)

theorem floorExists (s : Int) (hs : 0<s) : ∃ a, c.mem a s ∧ ¬c.mem (a+1) s := by
  obtain ⟨p,q,l,u⟩ := c.bounds
  have lo : c.mem (p*s) s := c.down hs (by decide) (by rw [Int.mul_one];omega) l
  have hi : ¬ c.mem (q*s) s := fun h => u (c.down (by decide) hs (by rw [Int.mul_one];omega) h)
  have search (n : Nat) (a : Int) (ha : c.mem a s) (h : q*s≤a+n) :
      ∃ b, c.mem b s ∧ ¬c.mem (b+1) s := by
    induction n generalizing a with
    | zero =>
      exact False.elim (hi (c.down hs hs
        (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hs)) ha))
    | succ n ih =>
      by_cases b : c.mem (a+1) s
      · exact ih _ b (by omega)
      exact ⟨a,ha,b⟩
  exact search (q*s-p*s).toNat _ lo (by omega)

noncomputable def floor (s : Int) : Int :=
  if hs : 0<s then Classical.choose (c.floorExists s hs) else 0

theorem floorSpec {s : Int} (hs : 0<s) :
    c.mem (c.floor s) s ∧ ¬c.mem (c.floor s+1) s := by
  rw [floor,dif_pos hs];exact Classical.choose_spec (c.floorExists s hs)

theorem greatest {a s : Int} (hs : 0<s) (h : c.mem a s) : a≤c.floor s := by
  apply Classical.byContradiction;intro bad
  exact (c.floorSpec hs).2 (c.down hs hs
    (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hs)) h)

theorem scale {s r : Int} (hs : 0<s) (hr : 0<r) :
    r*c.floor s ≤ c.floor (r*s) ∧ c.floor (r*s)<r*c.floor s+r := by
  have ht := Int.mul_pos hr hs
  constructor
  · apply c.greatest ht
    exact c.down ht hs (by rw [Int.mul_assoc,Int.mul_left_comm (c.floor s) r];omega)
      (c.floorSpec hs).1
  apply Classical.byContradiction;intro bad
  apply (c.floorSpec hs).2
  apply c.down hs ht _ (c.floorSpec ht).1
  rw [Int.mul_left_comm _ r,←Int.mul_assoc,Int.mul_add,Int.mul_one]
  exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hs)

noncomputable def real : Real :=
  ⟨c.floor,by intro s r hs hr;have := c.scale hs hr;omega⟩

-- Exact comparison with every rational recovers the original cut.
theorem recover (a b : Int) (hb : 0<b) :
    c.mem a b ↔ NN (fun s => b*c.real.sample s-a*s) := by
  constructor
  · intro h
    apply grid hb
    intro r hr
    change 0≤b*c.floor (b*r)-a*(b*r)
    have t := Int.mul_le_mul_of_nonneg_left (c.greatest hb h) (Int.le_of_lt hr)
    have e := Int.mul_le_mul_of_nonneg_left (Int.le_trans t (c.scale hb hr).1) (Int.le_of_lt hb)
    rw [Int.mul_comm r b] at e
    rw [Int.mul_comm r a,Int.mul_left_comm b a] at e;omega
  intro h
  apply Classical.byContradiction;intro bad
  obtain ⟨k,hk,up⟩ := c.openAbove hb bad
  obtain ⟨s,hs,lo⟩ := h k hk
  have l := lo 1 (by decide)
  rw [Int.mul_one,Int.mul_sub,←Int.mul_assoc,←Int.mul_assoc] at l
  apply up
  apply c.down (Int.mul_pos hk hb) hs _ (c.floorSpec hs).1
  rw [Int.sub_mul,Int.one_mul,Int.mul_comm (c.floor s)]
  change -s≤k*b*c.floor s-k*a*s at l
  omega
def atZero : Cut where
  mem := fun a _ => a≤0
  bounds := ⟨0,1,by decide,by decide⟩
  down := by
    intro a b p q hb hq le hp
    have t := Int.mul_nonpos_of_nonpos_of_nonneg hp (Int.le_of_lt hb)
    apply Int.le_of_mul_le_mul_right _ hq
    rw [Int.zero_mul];omega
  openAbove := by
    intro a b hb h
    change ¬a≤0 at h
    exact ⟨2,by decide,by omega⟩
example : NN (fun s => 3*atZero.real.sample s-0*s) :=
  (recover atZero 0 3 (by decide)).mp (Int.le_refl _)
#print axioms scale
#print axioms recover
end Cut
end Sigma
