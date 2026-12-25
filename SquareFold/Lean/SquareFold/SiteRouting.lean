module

public import SquareFold.SiteOwners

/-! Pure placement obligations for the owner's two lists. They do
not depend on which of the two pricing rules will be applied. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP SquareFold.Units
open Cuts (boundary destination)

structure Routing {w : Word} (b : Board w) (s t : Finset ℤ) : Prop where
  moved : ∀ p, p.1 ∈ heads s → p.2 ∈ reflect (-1) (heads t) →
    boundary (heads s) (reflect (-1) (heads t)) p → 0 < volume s t p →
    let k := destination (heads s) (reflect (-1) (heads t)) p
    ∃ X Y, Rectangle b X Y ∧ volume s t p = Rectangle.size X Y ∧
      ∀ q, Belongs s t k q → Earliest s t k q → Before s t b.n k q X Y
  kept : ∀ k p, Belongs s t k p → ¬ boundary (heads s) (reflect (-1) (heads t)) p →
    0 < volume s t p →
    ∃ X Y, Rectangle b X Y ∧ volume s t p = Rectangle.size X Y ∧
      After s t b.n k p X Y ∧ ∀ q, Adjacent s t k p q → Before s t b.n k q X Y

variable {w : Word} {b : Board w} {s t : Finset ℤ} {c : ℕ} {rev : Bool}

theorem Routing.send (r : Routing b s t) (m : Bool) :
    Dispatch b m s t (fun p => Replay.blockCost m (volume s t p)) where
  moved p i j h := by
    rcases Nat.eq_zero_or_pos (volume s t p) with e|a
    · left; rw [e]; rfl
    obtain ⟨X,Y,u,v,z⟩ := r.moved p i j h a
    exact Or.inr ⟨X,Y,u,congrArg _ v,z⟩
  kept k p i h := by
    rcases Nat.eq_zero_or_pos (volume s t p) with e|a
    · left; rw [e]; rfl
    obtain ⟨X,Y,u,v,z⟩ := r.kept k p i h a
    exact Or.inr ⟨X,Y,u,congrArg _ v,z⟩

theorem Routing.placed (r : Routing (board rev (selected w c))
    (X rev (arms w c).1) (Y rev (arms w c).2)) :
    Drawing.Placed c rev (arms w c).1 (arms w c).2 := by
  intro i _ hi
  unfold Drawing.bill at hi ⊢
  rw [amount] at hi ⊢
  exact (r.send i.1).place (k := i.2) (selected_frame w c rev) hi

end SquareFold.Sites
