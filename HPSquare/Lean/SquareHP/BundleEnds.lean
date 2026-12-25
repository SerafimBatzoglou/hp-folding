module

public import SquareHP.Bundle

/-! For a common boundary it suffices that one side uses only the
    designated ports there. Exclusivity on the other side pins the
    lane, even if that support occupies other boundary sites. -/
@[expose] public section
namespace SquareHP.Draw
variable {a b c : Ports} {m n : Costs} {S T U : Regions}

theorem Bundle.ends (d : Bundle a b n S) {r : ℕ} (i : r ≤ 4) :
    S r (a r) ∧ S r (b r) := by
  obtain ⟨pos,f,l,k,_,_,u⟩ := d.lane r i
  exact ⟨l ▸ u 0 pos,k ▸ u _ (by omega)⟩

theorem Bundle.first_touch (d : Bundle b c n T)
    (pin : ∀ r, r ≤ 4 → ∀ s, s ≤ 4 → ∀ p, S r p → T s p → p = b r) : Touch S T b := by
  intro r i s j p u v
  obtain rfl := pin r i s j p u v
  exact ⟨d.exclusive r i s j _ (d.ends i).1 v,rfl⟩

theorem Bundle.last_touch (d : Bundle a b m S)
    (pin : ∀ r, r ≤ 4 → ∀ s, s ≤ 4 → ∀ p, S r p → T s p → p = b s) : Touch S T b := by
  intro r i s j p u v
  obtain rfl := pin r i s j p u v
  obtain rfl := d.exclusive r i s j _ u (d.ends j).2
  exact ⟨rfl,rfl⟩

def Apart (S T : Regions) := ∀ r, r ≤ 4 → ∀ s, s ≤ 4 → ∀ p, S r p → T s p → False

theorem Apart.symm (d : Apart S T) : Apart T S :=
  fun r i s j p x y => d s j r i p y x

theorem Touch.append (d : Touch S T b) (k : Apart S U) : Touch S (mergeSites T U) b := by
  intro r i s j p u v
  exact v.elim (d r i s j p u) (fun t => (k r i s j p u t).elim)

theorem Touch.prepend (d : Touch T U b) (k : Apart S U) : Touch (mergeSites S T) U b := by
  intro r i s j p u v
  exact u.elim (fun t => (k r i s j p t v).elim) (fun t => d r i s j p t v)

theorem Touch.symm (d : Touch S T b) : Touch T S b := by
  intro r i s j p u v
  obtain ⟨rfl,w⟩ := d s j r i p v u
  exact ⟨rfl,w⟩

end SquareHP.Draw
