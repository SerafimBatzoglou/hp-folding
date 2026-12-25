module

public import CubicHP.Reduction
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! The 64 pair comparisons of ROW_BANDS imply a common signed multiplier.
Its sign is chosen for each parity before selecting the price table. -/
@[expose] public section
namespace CubicHP.Ratio.Bands

def τ : ℚ := 921 / 10000
def z : ℚ := 1 / 24
def x : ℚ := 1 / 12

structure Offer where
  gain : ℚ
  change : ℚ
  price : ℕ

def Offer.markers (a : Offer) (k : ℚ) := k - a.change
def Offer.rate (a : Offer) (k : ℚ) := (a.gain - τ * k) / a.markers k

/-- Table size, high or low prices, and reading direction, respectively. -/
abbrev Index := Bool × Bool × Bool
abbrev Row := Index → Offer
abbrev Rows := Bool → Row

def Admissible (k : ℚ) (a : Offer) : Prop :=
  0 < a.markers k ∧ τ*a.change ≤ a.gain

def gainPair (k : ℚ) (a b : Offer) :=
  (b.markers k * a.gain + a.markers k * b.gain) / (a.markers k + b.markers k)

def Physical (k c : ℕ) (r : Rows) : Prop :=
  (∀ i t, Admissible k (r i t)) ∧
  (∀ t u, 3*(k:ℚ)/2 + gainPair k (r false t) (r true u) ≤ c + 232)

theorem rate_floor {k : ℚ} {a : Offer} (h : Admissible k a) :
    -τ ≤ a.rate k := by
  rw [Offer.rate, le_div_iff₀ h.1]
  unfold Offer.markers
  linarith only [h.2]

theorem rate_pair {k : ℚ} {a b : Offer} (ha : Admissible k a) (hb : Admissible k b)
    (low : gainPair k a b < τ*k) : a.rate k + b.rate k < 0 := by
  rw [gainPair,div_lt_iff₀ (add_pos ha.1 hb.1)] at low
  rw [Offer.rate,Offer.rate,div_add_div _ _ ha.1.ne' hb.1.ne',
    div_lt_iff₀ (mul_pos ha.1 hb.1)]
  linarith only [low]

def Bounded (k w : ℚ) (r : Row) :=
  ∀ t, (r t).gain + w*(r t).change ≤ (τ+w)*k

theorem rate_bound {k w : ℚ} {a : Offer} (h : Admissible k a) (e : a.rate k ≤ w) :
    a.gain + w*a.change ≤ (τ+w)*k := by
  rw [Offer.rate,div_le_iff₀ h.1] at e
  unfold Offer.markers at e
  linarith only [e]

theorem balance {k c : ℕ} {r : Rows} (p : Physical k c r)
    (fail : ¬ 15921 * k ≤ 10000 * (c + 232)) :
    ∃ (i : Bool) (w : ℚ), 0 ≤ w ∧ w ≤ τ ∧ Bounded k w (r i) ∧ Bounded k (-w) (r (!i)) := by
  have fail' : (10000:ℚ) * (c + 232) < 15921 * (k:ℚ) := by exact_mod_cast lt_of_not_ge fail
  have best (i : Bool) : ∃ u, ∀ t, (r i t).rate k ≤ (r i u).rate k := by
    obtain ⟨u,_,h⟩ := Finset.univ.exists_max_image (fun t => (r i t).rate k)
      Finset.univ_nonempty
    exact ⟨u,fun t => h t (Finset.mem_univ _)⟩
  obtain ⟨a,ha⟩ := best false
  obtain ⟨b,hb⟩ := best true
  have low : gainPair k (r false a) (r true b) < τ*k := by
    unfold τ
    linarith only [p.2 a b,fail']
  have negative := rate_pair (p.1 false a) (p.1 true b) low
  suffices ∃ (i : Bool) (u v : Index),
      (∀ t, (r i t).rate k ≤ (r i u).rate k) ∧
      (∀ t, (r (!i) t).rate k ≤ (r (!i) v).rate k) ∧
      (r (!i) v).rate k ≤ (r i u).rate k ∧
      (r i u).rate k + (r (!i) v).rate k < 0 by
    obtain ⟨i,u,v,high,other,le,neg⟩ := this
    have floor := rate_floor (p.1 (!i) v)
    let w := max 0 ((r i u).rate k)
    have tau : 0 ≤ τ := by norm_num [τ]
    have upper : w ≤ τ := max_le tau (by linarith only [neg,floor])
    have below : (r (!i) v).rate k ≤ -w := by
      have aux : w ≤ -(r (!i) v).rate k :=
        max_le (by linarith only [neg,le]) (by linarith only [neg])
      linarith only [aux]
    exact ⟨i,w,le_max_left _ _,upper,
      fun t => rate_bound (p.1 i t) ((high t).trans (le_max_right _ _)),
      fun t => rate_bound (p.1 (!i) t) ((other t).trans below)⟩
  rcases le_total ((r true b).rate k) ((r false a).rate k) with h|h
  · exact ⟨false,a,b,ha,hb,h,negative⟩
  exact ⟨true,b,a,hb,ha,h,by simpa only [Bool.not_true,add_comm] using negative⟩

end CubicHP.Ratio.Bands
