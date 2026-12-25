module

public import CubicHP.CutLanes

/-! Select explicit bonus-bearing interiors of the four tracks and
charge only dummies actually used in the drawing. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Schedule
open Finset
noncomputable section

def margin (c : Schedule) (o : Bool) := if c.rev o then 3 else 1

def strip (c : Schedule) (o : Bool) (k : ℕ) :=
  (range (c.n-4)).image (fun a => k + c.margin o + a)

def core (c : Schedule) (o : Bool) := c.strip o 0 ∪ c.strip o c.n

def inner (c : Schedule) (o : Bool) := (c.core o).image (c.pin o)

def bonus (c : Schedule) (o : Bool) := ∑ i ∈ c.core o, c.s.bonus (c.pin o i)
def missing (c : Schedule) (o : Bool) := ∑ i ∈ range (2*c.n), c.s.dummy (c.pin o i)

def demand (c : Schedule) := 6*c.n + (c.bonus false + c.bonus true)
def debit (c : Schedule) := 4 + 3*(c.missing false + c.missing true)
def value (c : Schedule) := c.demand - c.debit

variable {c : Schedule} {o : Bool} {a k : ℕ}

theorem mem_strip : a ∈ c.strip o k ↔ k + c.margin o ≤ a ∧ a < k + c.margin o + (c.n-4) := by
  rw [strip,mem_image]
  constructor
  · rintro ⟨i,b,rfl⟩
    rw [mem_range] at b
    omega
  · intro b
    exact ⟨a-(k+c.margin o),mem_range.mpr (by omega),by omega⟩

theorem strip_card (c : Schedule) (o : Bool) (k : ℕ) : (c.strip o k).card = c.n-4 := by
  rw [strip,card_image_iff.mpr,card_range]
  exact fun _ _ _ _ e => Nat.add_left_cancel e

theorem strip_lt (m : a ∈ c.strip o k) : k ≤ a ∧ a < k + c.n := by
  rw [mem_strip] at m
  unfold margin at m
  split at m <;> omega

theorem core_lt (m : a ∈ c.core o) : a < 2*c.n := by
  rcases mem_union.mp m with q|q <;> have := strip_lt q <;> omega

theorem core_card (c : Schedule) (o : Bool) : (c.core o).card = 2*(c.n-4) := by
  rw [core,card_union_of_disjoint,strip_card,strip_card,two_mul]
  apply disjoint_left.mpr
  intro a x y
  have := strip_lt x
  have := strip_lt y
  omega

/-- In the forward reading a credited anchor has one predecessor and
three successors. Reversal swaps these two conditions. -/
theorem core_test (h : a < c.n) (k0 : k = 0 ∨ k = c.n) :
    k+a ∈ c.core o ↔
    if c.rev o then 3 ≤ a ∧ a+1 < c.n else 1 ≤ a ∧ a+3 < c.n := by
  rw [core,mem_union,mem_strip,mem_strip]
  unfold margin
  split <;> omega

namespace OK
variable (g : c.OK)
include g

theorem core_inj (o : Bool) : Set.InjOn (c.pin o) ↑(c.core o) :=
  fun _ m _ r => g.pin_inj o (core_lt m) (core_lt r)

theorem inner_count (o : Bool) : (c.inner o).card = 2*(c.n-4) :=
  (card_image_iff.mpr (g.core_inj o)).trans (core_card _ _)

theorem inner_mass (o : Bool) : mass (c.inner o) c.s.bonus = c.bonus o :=
  sum_image (g.core_inj o)

theorem inner_sub (o : Bool) : c.inner o ⊆ c.s.side c.cut o := by
  intro i m
  obtain ⟨r,t,rfl⟩ := mem_image.mp m
  exact g.pin_side _ (core_lt t)

theorem dummy_le (o : Bool) :
    c.missing o ≤ mass (c.s.side c.cut o) c.s.dummy := by
  have inj : Set.InjOn (c.pin o) ↑(range (2*c.n)) :=
    fun _ m _ r => g.pin_inj o (mem_range.mp m) (mem_range.mp r)
  unfold missing mass
  rw [← sum_image inj]
  apply sum_le_sum_of_subset
  intro i m
  obtain ⟨r,t,rfl⟩ := mem_image.mp m
  exact g.pin_side _ (mem_range.mp t)

theorem paid {score : ℕ} (p : 5 ≤ c.len → c.value ≤ score) : c.s.Paid c.cut score := by
  intro b
  have dis : Disjoint (c.inner false) (c.inner true) :=
    Disjoint.mono (g.inner_sub _) (g.inner_sub _) (c.s.disjoint c.cut)
  refine ⟨c.inner false ∪ c.inner true,union_subset_union (g.inner_sub _) (g.inner_sub _),?_,?_⟩
  · change 4*c.n ≤ _
    rw [card_union_of_disjoint dis,g.inner_count,g.inner_count]
    omega
  · have v := p b
    unfold value demand debit at v
    change 6*c.n + _ ≤ score + 4 + 3*c.s.tally c.cut c.s.dummy
    rw [mass,sum_union dis]
    have l := g.inner_mass false
    have r := g.inner_mass true
    unfold mass at l r
    rw [l,r,Roll.tally]
    have := g.dummy_le false
    have := g.dummy_le true
    omega

end OK
end
end CubicHP.Ratio.Slide.Schedule
