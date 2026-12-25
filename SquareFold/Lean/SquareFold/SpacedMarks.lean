module

public import SquareFold.SpacedCredit
public import SquareFold.Centers

/-! An independent set of marks at distance two can use at most
one mark in each twice-marked unit. This applies on both sides
of a directed edge, by reflection. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP

def Separated (s : Finset ℤ) := ∀ z ∈ s, z+2 ∉ s

variable {s t R : Finset ℤ} {w : Word}

theorem separated_bound (sub : R ⊆ marks s t) (g : Separated R) :
    R.card + (both s t).card ≤ (marks s t).card := by
  let skipped : ℤ → ℤ := fun x => if x ∈ R then x+2 else x
  have count : (both s t).card ≤ (marks s t \ R).card := by
    apply Finset.card_le_card_of_injOn skipped
    · intro x h
      obtain ⟨f,_,v⟩ := Finset.mem_filter.mp h
      unfold skipped
      split
      · exact Finset.mem_sdiff.mpr ⟨v,g x ‹_›⟩
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp f).1,‹_›⟩
    intro x h y k eq
    have a := (Finset.mem_filter.mp h).2.1
    have b := (Finset.mem_filter.mp k).2.1
    have u : x+2 ≠ y := fun t => apart a (t.symm ▸ b)
    have v : y+2 ≠ x := fun t => apart b (t.symm ▸ a)
    unfold skipped at eq
    split_ifs at eq <;> omega
  rw [Finset.card_sdiff_of_subset sub] at count
  have := Finset.card_le_card sub
  omega

theorem long_le (s t : Finset ℤ) : (longBoth s t).card ≤ (both s t).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem separated_loss (sub : R ⊆ s) (h : Separated R) :
    (marks R t).card + max (both s t).card (both t s).card ≤ (marks s t).card := by
  have a : marks R t ⊆ marks s t := by
    intro x i
    obtain ⟨l,r⟩ := Finset.mem_filter.mp i
    exact Finset.mem_filter.mpr ⟨sub l,r⟩
  have b : marks t R ⊆ marks t s := by
    intro x i
    obtain ⟨l,r⟩ := Finset.mem_filter.mp i
    exact Finset.mem_filter.mpr ⟨l,sub r⟩
  have a' : Separated (marks R t) :=
    fun _ i j => h _ (Finset.mem_filter.mp i).1 (Finset.mem_filter.mp j).1
  have b' : Separated (marks t R) := by
    intro z i j
    have e := (Finset.mem_filter.mp i).2
    exact h _ (Finset.mem_filter.mp j).2 (by rwa [show -(z+2)+2 = -z by omega])
  have u := separated_bound a a'
  have v := separated_bound b b'
  rw [marks_symm t R,marks_symm t s] at v
  omega

theorem marked_credit (sub : R ⊆ s) (h : Separated R) {P : ℤ}
    (lo : 6 ≤ P) (le : P ≤ (marks R t).card) :
    5*P^2-18*P ≤ 6*(matrix s t).credit := by
  have := separated_loss (t := t) sub h
  apply (matrix s t).spaced _ _ _ _ lo
  · exact Int.ofNat_le.mpr (long_le s t)
  · exact Int.ofNat_le.mpr (long_le t s)
  · change P ≤ ((marks s t).card:ℤ)-(both s t).card
    omega
  change P ≤ ((marks s t).card:ℤ)-(both t s).card
  omega

theorem centers_separated (rev : Bool) (s : Finset (Idx w)) : Separated (X rev (centers s)) := by
  intro z i j
  obtain ⟨u,a,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨v,b,e⟩ := Finset.mem_image.mp j
  have := center_gap a b
  have := center_gap b a
  unfold coord at e
  split at e <;> omega

theorem center_credit (rev : Bool) (A B : Finset (Idx w)) {P : ℤ}
    (lo : 6 ≤ P) (le : P ≤ (marks (X rev (centers A)) (Y rev B)).card) :
    5*P^2-18*P ≤ 6*cost A B rev :=
  marked_credit (Finset.image_mono _ (center_sub _)) (centers_separated _ _) lo le

end SquareFold.Units
