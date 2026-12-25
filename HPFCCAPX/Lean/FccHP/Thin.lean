module

public import FccHP.PacketRecovery

/-! A bad candidate can disqualify at most one good candidate
on any one side. Labels are optional so missing candidates may
be discarded as well. -/
@[expose] public section
namespace FccHP.Thin
variable {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
  {x y : α} {B : Finset α} {f : α → Option β}

def unique (f : α → Option β) (x : α) : Bool :=
  decide (∀ y ∈ (Finset.univ : Finset α), f x = f y → x = y)

theorem unique_iff : unique f x = true ↔ ∀ y, f x = f y → x = y := by
  simp [unique]

def spoiled (f : α → Option β) (B : Finset α) : Finset α :=
  Finset.univ.filter (fun x => x ∉ B ∧ unique f x = false)

theorem spoiled_le (inj : ∀ x y, x ∉ B → y ∉ B → f x = f y → x = y) :
    (spoiled f B).card ≤ B.card := by
  have subset : (spoiled f B).image f ⊆ B.image f := by
    intro b mem
    obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨out,fail⟩ := (Finset.mem_filter.mp m).2
    have bad : ¬ ∀ y, f x = f y → x = y := by
      intro h
      rw [unique_iff.mpr h] at fail
      contradiction
    obtain ⟨y,ne⟩ := not_forall.mp bad
    have eq : f x = f y := by
      by_contra n
      exact ne (fun e => (n e).elim)
    have inside : y ∈ B := Classical.byContradiction
      (fun n => ne (inj x y out n))
    exact Finset.mem_image.mpr ⟨y,inside,eq.symm⟩
  have le := Finset.card_le_card subset
  rw [Finset.card_image_of_injOn (fun x m y n => inj x y
    (Finset.mem_filter.mp m).2.1 (Finset.mem_filter.mp n).2.1)] at le
  exact le.trans Finset.card_image_le

end FccHP.Thin
