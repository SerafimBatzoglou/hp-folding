module

public import SquareHP.ReadDirection

/-! Charge discarded pieces to distinct mobile indices. The labels and
    indexing scheme are arbitrary, with no spatial order assumption. -/
@[expose] public section
namespace SquareHP.Strip

variable {ι : Type}

structure Catalog (I : Finset ι) (start len : ι → ℕ) (n : ℕ) : Prop where
  length : ∀ i ∈ I, 2 ≤ len i ∧ len i ≤ 30
  range : ∀ i ∈ I, start i + len i ≤ n
  separate : ∀ i ∈ I, ∀ k ∈ I, i ≠ k →
    start i + len i ≤ start k ∨ start k + len k ≤ start i

def lost (I : Finset ι) (start len : ι → ℕ) (D : Finset ℕ) :=
  I.filter fun i => ∃ j ∈ Finset.range (len i), start i+j ∈ D

variable {I : Finset ι} {start len : ι → ℕ} {n : ℕ} {D : Finset ℕ}
  {i k : ι} {j t : ℕ}

theorem survives (a : i ∈ I) (b : i ∉ lost I start len D) (c : j < len i) : start i+j ∉ D :=
  fun h => b (Finset.mem_filter.mpr ⟨a,j,Finset.mem_range.mpr c,h⟩)

namespace Catalog
variable (C : Catalog I start len n)
include C

theorem valid (a : i ∈ I) (b : j < len i) : start i+j < n := by
  have := C.range i a
  omega

theorem distinct (a : i ∈ I) (b : k ∈ I) (h : i ≠ k) (p : j < len i) (q : t < len k) :
    start i+j ≠ start k+t := by
  have := C.separate i a k b h
  omega

theorem cost (D : Finset ℕ) : (lost I start len D).card ≤ D.card := by
  let B := lost I start len D
  have witness (i : ι) (m : i ∈ B) : ∃ j, j < len i ∧ start i+j ∈ D := by
    obtain ⟨j,b,g⟩ := (Finset.mem_filter.mp m).2
    exact ⟨j,Finset.mem_range.mp b,g⟩
  let pick (i : B) := Classical.choose (witness i i.property)
  have spec (i : B) : pick i < len i.val ∧ start i.val + pick i ∈ D :=
    Classical.choose_spec (witness i i.property)
  let f (i : B) : D := ⟨start i.val + pick i,(spec i).2⟩
  apply Finset.card_le_card_of_injective (f := f)
  intro i k h
  apply Subtype.ext
  exact by_contra fun e =>
    C.distinct (Finset.mem_filter.mp i.property).1 (Finset.mem_filter.mp k.property).1
      e (spec i).1 (spec k).1 (congrArg Subtype.val h)

end Catalog
end SquareHP.Strip
