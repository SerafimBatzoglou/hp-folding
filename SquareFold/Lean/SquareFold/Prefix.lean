module

public import SquareFold.SmallBooks

/-! Use every checked initial range immediately. This gives the
standalone guarantee at the current frontier without presupposing
any of the larger population cases. -/
@[expose] public section
namespace SquareFold.Circle.Search
open SquareHP

def Prefix (b : ℕ) := ∀ {m : ℕ}, 3 ≤ m → m ≤ b → Covered m

theorem prefix_six : Prefix 6 := prefix_cases

namespace Prefix
variable {b : ℕ}

theorem more (h : Prefix b) (last : Covered (b+1)) : Prefix (b+1) := by
  intro m l u
  rcases u.eq_or_lt with rfl|small
  · exact last
  exact h l (by omega)

theorem extend (h : Prefix b) (tail : Remaining (b+1)) : Witnesses := by
  intro m j e
  by_cases small : m ≤ b
  · exact h e.1 small j e
  exact tail m (by omega) j e

theorem guarantee (h : Prefix b) (w : Word) (small : lo w ≤ b) (limit : lo w ≤ 26)
    (f : Fold w) : 3*f.score ≤ 8*(smallSearch (interval pick) w).score := by
  unfold smallSearch
  split
  · exact Fan.guarantee w ‹_› f
  have cov := h (by omega) small
  by_cases le : lo w ≤ 6
  · exact short_guarantee (by omega) le cov f
  have big : 7 ≤ lo w := by omega
  have order : lo w ≤ hi w := min_le_max
  have q := hit (w := w) cov (j := 0) (by unfold eligible; omega) le_rfl (by omega)
  rw [need,ite_eq_right (by omega)] at q
  have e := capacity f
  unfold cap at e
  unfold rungTarget at q
  split at e <;> omega

end Prefix
end SquareFold.Circle.Search
