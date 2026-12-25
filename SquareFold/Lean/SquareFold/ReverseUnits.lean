module

public import SquareFold.Mate

/-! A pairing from either end has maximum cardinality. Its first
sites cover every spacing-two edge. This proves that the two readings
of the same arm have identical counts. -/
@[expose] public section
namespace SquareFold.Units

variable {s : Finset ℤ} {x y : ℤ}

theorem separate (a : x ∈ pairs s) (b : y ∈ pairs s) :
    x+2 ≠ y ∧ y+2 ≠ x := by
  constructor
  · exact fun e => apart a (e ▸ b)
  exact fun e => apart b (e ▸ a)

theorem double_bound (s : Finset ℤ) : 2*(pairs s).card ≤ s.card := by
  let ends := (pairs s).image (fun x => x+2)
  have dis : Disjoint (pairs s) ends := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨y,p,rfl⟩ := Finset.mem_image.mp hy
    exact apart p hx
  have sub : pairs s ∪ ends ⊆ s := by
    intro x hx
    rcases Finset.mem_union.mp hx with a|b
    · exact start a
    obtain ⟨y,p,rfl⟩ := Finset.mem_image.mp b
    exact finish p
  have h := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at h
  have eq : ends.card = (pairs s).card := Finset.card_image_of_injective _ (by
    intro a b e
    change a+2=b+2 at e
    omega)
  omega

def count (s : Finset ℤ) := s.card-(pairs s).card

theorem cover (s : Finset ℤ) : s.card ≤ 2*count s := by
  have := double_bound s
  unfold count
  omega

theorem pair_count (s : Finset ℤ) : (pairs s).card+count s = s.card := by
  have := double_bound s
  unfold count
  omega

def reflect (c : ℤ) (s : Finset ℤ) := s.image (fun x => c-x)

theorem reflected {c : ℤ} : x ∈ reflect c s ↔ c-x ∈ s := by
  rw [reflect,Finset.mem_image]
  constructor
  · rintro ⟨a,h,rfl⟩
    rw [show c-(c-a)=a by omega]
    exact h
  exact fun h => ⟨c-x,h,by omega⟩

theorem twice (c : ℤ) (s : Finset ℤ) : reflect c (reflect c s) = s := by
  ext x
  rw [reflected,reflected,show c-(c-x)=x by omega]

theorem reflect_card (c : ℤ) (s : Finset ℤ) : (reflect c s).card = s.card := by
  apply Finset.card_image_of_injective
  intro a b h
  change c-a=c-b at h
  omega

def charge (s : Finset ℤ) (c x : ℤ) := if c-x ∈ pairs s then c-x else c-x-2

theorem reflected_le (c : ℤ) (s : Finset ℤ) : (pairs (reflect c s)).card ≤ (pairs s).card := by
  apply Finset.card_le_card_of_injOn (charge s c)
  · intro x hx
    have first := reflected.mp (start hx)
    have last := reflected.mp (finish hx)
    change charge s c x ∈ pairs s
    unfold charge
    split
    · assumption
    rw [criterion,show c-x-2+2=c-x by omega]
    exact ⟨by rw [show c-x-2=c-(x+2) by omega]; exact last,first,‹_›⟩
  intro x hx y hy e
  have := separate hx hy
  unfold charge at e
  split_ifs at e <;> omega

theorem reverse_count (c : ℤ) (s : Finset ℤ) : count (reflect c s) = count s := by
  have h := reflected_le c (reflect c s)
  rw [twice] at h
  rw [count,count,reflect_card,le_antisymm (reflected_le c s) h]

end SquareFold.Units
