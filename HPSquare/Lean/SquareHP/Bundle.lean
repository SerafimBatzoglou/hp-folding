module

public import SquareHP.GridRuns
public import SquareHP.Ribbon

/-! Paths between five pairs of sites, with edge counts per lane.
    The support of a bundle includes the joining endpoints. -/
@[expose] public section
namespace SquareHP.Draw

abbrev Ports := ℕ → Site
abbrev Costs := ℕ → ℕ

def eastPort (x y : ℤ) (r : ℕ) : Site := (x,y+((r:ℤ)-2))
def westPort (x y : ℤ) (r : ℕ) : Site := (x,y-((r:ℤ)-2))

structure Bundle (a b : Ports) (n : Costs) (S : Regions) : Prop where
  lane : ∀ r, r ≤ 4 → Run (a r) (b r) (n r+1) (S r)
  exclusive : ∀ r, r ≤ 4 → ∀ s, s ≤ 4 → ∀ p, S r p → S s p → r = s

def Touch (S T : Regions) (b : Ports) :=
  ∀ r, r ≤ 4 → ∀ s, s ≤ 4 → ∀ p, S r p → T s p → r = s ∧ p = b r

def mergeSites (S T : Regions) : Regions := fun r p => S r p ∨ T r p

namespace Bundle
variable {a b c : Ports} {n m : Costs} {S T : Regions}

theorem join (u : Bundle a b n S) (v : Bundle b c m T) (h : Touch S T b) :
    Bundle a c (fun r => n r+m r) (mergeSites S T) := by
  constructor
  · exact fun r i => (u.lane r i).connect (v.lane r i) (fun p x y => (h r i r i p x y).2)
  intro r i s j p x y
  rcases x with g|g <;> rcases y with w|w
  · exact u.exclusive r i s j p g w
  · exact (h r i s j p g w).1
  · exact (h s j r i p w g).1.symm
  exact v.exclusive r i s j p g w

theorem reverse (u : Bundle a b n S) : Bundle b a n S :=
  ⟨fun r i => (u.lane r i).reverse,u.exclusive⟩

theorem recost (u : Bundle a b n S) (e : ∀ r, r ≤ 4 → n r = m r) : Bundle a b m S :=
  ⟨fun r i => by rw [← e r i]; exact u.lane r i,u.exclusive⟩

end Bundle
end SquareHP.Draw
