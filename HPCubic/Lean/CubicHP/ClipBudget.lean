module

public import CubicHP.Meeting

/-! Numerical budgets for clipping, with zero or one dummy per arm.
The number of witnessed protected and priority blocks is bounded
from the number of secondary H's on each arm. -/
@[expose] public section
namespace CubicHP.Ratio.Meeting
noncomputable section
open Circle Suffix

def groups (s t : ℕ) := min s t / 8 - 1

structure Side (s a l : ℕ) : Prop where
  enough : 2*l + 1 ≤ s / 4
  protected_limit : a < 22*l
  priority_limit : a < 12*(2*l+1)

structure Budget (s t a b : ℕ) : Prop where
  long : 2086 ≤ min s t
  left : Side s a (groups s t)
  right : Side t b (groups s t)
  deficit : s + t ≤ 16 * groups s t + 144
  discarded : ∀ x y : ℕ, x ≤ 1 → y ≤ 1 →
    (s+x)/4 + (t+y)/4 ≤ 4 * groups s t + 36

theorem Side.protect {s a l d : ℕ} (h : Side s a l) (witnesses : 22*d ≤ a) : d < l := by
  have := h.protected_limit
  omega

theorem Side.prioritize {s a l d : ℕ} (h : Side s a l) (witnesses : 12*d ≤ a) :
    d ≤ 2*l+1 := by
  have := h.priority_limit
  omega

theorem clip {s t a b k : ℕ} (large : 11000 ≤ k)
    (lo : s ≤ t + 114) (hi : t ≤ s + 114) (total : 2*k ≤ 5*(s+t))
    (fst : 2*a ≤ 5*s) (snd : 2*b ≤ 5*t) : Budget s t a b := by
  have long : 2086 ≤ min s t := by omega
  have side (m c : ℕ) (l : min s t ≤ m) (u : m ≤ min s t + 114) (w : 2*c ≤ 5*m) :
      Side m c (groups s t) := by
    unfold groups
    constructor <;> omega
  refine ⟨long,side s a (by omega) (by omega) fst,side t b (by omega) (by omega) snd,?_,?_⟩
  · unfold groups
    omega
  · intro x y l r
    unfold groups
    omega

theorem budget {w : Word} {s t : ℕ → ℕ}
    (l : Scan (primary w) (size w) s) (r : Scan (opposite w) (size w) t)
    (large : 11000 ≤ minority w) :
    let i := choose s t (size w)
    let j := size w-i
    Budget (s i) (t j) (i - tally (primary w) i) (j - tally (opposite w) j) := by
  let i := choose s t (size w)
  let j := size w-i
  obtain ⟨a,b,c⟩ := near l r
  change i ≤ size w at a
  have d : j ≤ size w := Nat.sub_le _ _
  have e := (cut (w := w) (i := i) (j := j) (Nat.add_sub_of_le a)).1
  have := l.two_fifths a
  have := r.two_fifths d
  have := l.input _ a
  have := r.input _ d
  change s i ≤ t j + 113 at b
  change t j ≤ s i + 113 at c
  exact clip (s := s i) (t := t j) (a := i - tally (primary w) i)
    (b := j - tally (opposite w) j) large (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Counts in the loss estimate of SHIFT_DOUBLE §5. The geometry
must still justify each individual charge. -/
theorem loss {discard light turn ends repairs miss : ℕ}
    (d : discard ≤ 36) (sum : light + turn ≤ discard)
    (t : turn ≤ 2) (e : ends ≤ 8) (r : repairs ≤ discard + 10) (m : miss ≤ 144) :
    2*(22*light + 94*turn + 62*ends + 16*repairs + 24 + 6 + 6 + 4) + 3*miss ≤ 2*2424 := by
  omega

end
end CubicHP.Ratio.Meeting
