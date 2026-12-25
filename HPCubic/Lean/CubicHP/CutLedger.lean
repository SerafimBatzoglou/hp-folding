module

public import CubicHP.CutAverage

/-! Signed marker accounting. A deleted center disappears from
the merged list. A dummy enters the list and costs three contacts. -/
@[expose] public section
namespace CubicHP.Ratio.Slide
open Finset Bands

def mass (s : Finset ℕ) (f : ℕ → ℕ) := ∑ i ∈ s, f i

def point (d b : ℕ → ℕ) (i : ℕ) : ℚ := 3/2 - 3*(d i:ℚ) + b i

theorem mass_eq (s : Finset ℕ) (d b : ℕ → ℕ) :
    (∑ i ∈ s, point d b i) = 3*(s.card:ℚ)/2 - 3*mass s d + mass s b := by
  simp only [point,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    mass,Nat.cast_sum]
  ring

structure Edit (k : ℕ) (a : Offer) (m d b : ℕ) : Prop where
  fits : m ≤ k+d
  change : a.change = (k+d-m:ℕ) - (d:ℚ)
  gain : 2*a.gain + 3*((k+d-m:ℕ) + (d:ℚ)) = 2*(b:ℚ)

variable {a : Offer} {m k r d b m' d' b' : ℕ}

namespace Edit

theorem markers (u : Edit k a m d b) : a.markers k = m := by
  have := u.fits
  rw [Offer.markers,u.change,Nat.cast_sub this,Nat.cast_add]
  ring

theorem total (u : Edit k a m d b) :
    3*(m:ℚ)/2 - 3*d + b = 3*(k:ℚ)/2 + a.gain := by
  have h := u.gain
  rw [Nat.cast_sub u.fits,Nat.cast_add] at h
  linarith only [h]

theorem plain (l h : Bool) (k : ℕ) : Edit k (Bands.total l h []) k 0 0 := by
  constructor <;> simp [Bands.total]

theorem add {l h : Bool} {t : Tile} {ts : List Tile}
    (u : Edit k (t.offer l h) m d b) (v : Edit r (Bands.total l h ts) m' d' b') :
    Edit (k+r) (Bands.total l h (t::ts)) (m+m') (d+d') (b+b') := by
  have := u.fits
  have := v.fits
  have e : k+r+(d+d')-(m+m') = k+d-m+(r+d'-m') := by omega
  constructor
  · omega
  · simp only [Bands.total,u.change,v.change,e,Nat.cast_add]
    ring
  simp only [Bands.total,e,Nat.cast_add]
  linarith only [u.gain,v.gain]

end Edit

structure Roll where
  p : ℕ
  q : ℕ
  color : ℕ → Bool
  dummy : ℕ → ℕ
  bonus : ℕ → ℕ

namespace Roll

def size (s : Roll) := s.p+s.q
def part (s : Roll) := row s.size s.color
def side (s : Roll) (j : ℕ) := selected s.size s.q j s.color
def length (s : Roll) (j : ℕ) := (s.side j false).card
def tally (s : Roll) (j : ℕ) (f : ℕ → ℕ) :=
  mass (s.side j false) f + mass (s.side j true) f

structure Correct (s : Roll) (k : ℕ) (x y : Offer) : Prop where
  left : 0 < s.p
  right : 0 < s.q
  first : (s.part false).card = s.p
  second : (s.part true).card = s.q
  front : Edit k x s.p (mass (s.part false) s.dummy) (mass (s.part false) s.bonus)
  rear : Edit k y s.q (mass (s.part true) s.dummy) (mass (s.part true) s.bonus)
  max : ∀ i < s.size, s.bonus i ≤ 9

variable {s : Roll} {j : ℕ} {x y : Offer}

theorem Correct.counts (u : s.Correct k x y) :
    Counts k x y s.p s.q s.color (point s.dummy s.bonus) := by
  refine ⟨u.left,u.right,u.first,u.second,u.front.markers,u.rear.markers,?_,?_⟩
  · change (∑ i ∈ s.part false, _) = _
    rw [mass_eq,u.first]
    exact u.front.total
  change (∑ i ∈ s.part true, _) = _
  rw [mass_eq,u.second]
  exact u.rear.total

theorem Correct.equal (u : s.Correct k x y) (l : j < s.size) :
    (s.side j true).card = s.length j := (balanced _ u.second l).symm

theorem Correct.bonus_le (u : s.Correct k x y) (l : j < s.size) :
    s.tally j s.bonus ≤ 18*s.length j := by
  have h (o : Bool) : mass (s.side j o) s.bonus ≤ (s.side j o).card*9 := by
    have b : ∑ i ∈ s.side j o, s.bonus i ≤ ∑ _i ∈ s.side j o, (9:ℕ) :=
      sum_le_sum fun i hi => u.max i (mem_range.mp (mem_filter.mp hi).1)
    simpa [mass] using b
  have f := h false
  have g := h true
  rw [u.equal l] at g
  unfold tally length at *
  omega

theorem Correct.value (u : s.Correct k x y) (l : j < s.size) :
    credit s.size s.q j s.color (point s.dummy s.bonus) =
      3*(s.length j:ℚ) - 3*s.tally j s.dummy + s.tally j s.bonus := by
  change (∑ i ∈ s.side j false, _) + (∑ i ∈ s.side j true, _) = _
  rw [mass_eq,mass_eq,u.equal l]
  simp only [length,tally,Nat.cast_add]
  ring

end Roll
end CubicHP.Ratio.Slide
