module

public import CubicHP.GoodCopy

/-! One word for all thresholds. The list of decoded packings
    depends on the returned walk, never on the unknown feasible prefix. -/
@[expose] public section
namespace CubicHP.Threshold

open Code
variable {J q r Δ : ℕ} {s : Fin J → ℕ} (G : ∀ i, Graph (s i)) (γ : Family r)
def word := (combine r G).union.codedWord γ

def read (big : 4096 ≤ r) (f : Fold (word G γ)) (i : Fin J) (a : Fin (count r s i)) :=
  unpack r G ((combine r G).union.decodeWord γ big f) i a

theorem length_bound (h : 4096 ≤ r) (pos : ∀ i, 0 < s i) :
    let N := 4*base r s*(r^100)^J
    (word G γ).length ≤ 1 + 6*N*Spell.perStrand N (K (r^4)*(2^(2*r)+6*N)) := by
  have le := total_upper h pos
  have bw := Nat.mul_le_mul_left (K (r^4))
    (Nat.add_le_add_left (Nat.mul_le_mul_left 6 le) (2^(2*r)))
  apply ((combine r G).union.coded_length γ h).trans
  refine Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 6 le) ?_) 1
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left 78 (Nat.add_le_add_right bw 1))
    (Nat.mul_le_mul_left 10000 (Nat.add_le_add_right (Nat.add_le_add le bw) 10))) 1

theorem at_threshold (h : Ready q Δ J r) (expand : ImageBound γ)
    (pos : ∀ i, 0 < s i) (deg : ∀ i, (G i).degreeBound Δ) (f : Fold (word G γ))
    {a : ℕ} (allow : a ≤ 2) (near : Approx f a (2^r))
    (k : Fin J) (feasible : ∀ i ≤ k, Perfect (G i)) :
    ∃ c, (G k).Packing (read G γ h.big f k c) ∧
      q*(s k - (read G γ h.big f k c).card) < s k := by
  obtain ⟨large,nonzero,bound,small⟩ := weights h.big pos k
  obtain ⟨p,pack,missing⟩ := comparison r G k feasible
  have tail : r^100 * (total r s - p.card) ≤ 4 * weight r s k := by rwa [missing]
  obtain ⟨ok,loss⟩ := h.extract _ γ expand large (copy_degree r G deg) nonzero bound
    pack tail f allow near
  exact good_copy G k ok loss

end CubicHP.Threshold
