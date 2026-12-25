module

public import HP3D.SixHorizontal

/-! Each mark sees the two cuts at its own column and the immediately preceding column. At a boundary use the facing rule, with no outward mark at the first column. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows
noncomputable section
namespace Missing

variable {x b : ℤ} {l : List Chunk} {f : Bool} {c : Chunk}

theorem marked_left (e : c.markL=true) : c.m=3 :=
  c.special (by simp [show c.mark=some false from of_decide_eq_true e])

theorem marked_right (e : c.markR=true) : c.m=3 :=
  c.special (by simp [show c.mark=some true from of_decide_eq_true e])

theorem previous (p : Planned (c::l) f) (e : x ∈ mask true b (c::l)) :
    x ∈ mask false b (c::l) ∧ (x-1 ∈ mask false b (c::l) ∨ (x=b ∧ c.markL=true)) := by
  induction l generalizing c f b <;> rw [mask] <;> rcases mem_union.mp e with a|a
  all_goals try
    · rcases at_one.mp a with ⟨rfl,h⟩|⟨rfl,h⟩
      · have v := (Tiles.both (marked_left h)).1
        exact ⟨mem_union_left _ (at_one.mpr (.inl ⟨rfl,v⟩)),.inr ⟨rfl,h⟩⟩
      have v := marked_right h
      have t : c.n=2 := by rw [c.size,v]; rfl
      obtain ⟨r,s⟩ := Tiles.both v
      exact ⟨mem_union_left _ (at_one.mpr (.inr ⟨rfl,s⟩)),
        .inl (mem_union_left _ (at_one.mpr (.inl ⟨by omega,r⟩)))⟩
  · simp [mask] at a
  · rename_i d l ih
    obtain ⟨j,k⟩ := ih p.tail a
    refine ⟨mem_union_right _ j,.inl ?_⟩
    rcases k with y|⟨rfl,h⟩
    · exact mem_union_right _ y
    exact mem_union_left _ (at_one.mpr (.inr ⟨rfl,p.1.backward h⟩))

theorem shadow (p : Planned l f) (d : noLeft l) (e : x ∈ mask true b l) :
    x ∈ mask false b l ∧ x-1 ∈ mask false b l := by
  cases l with
  | nil => simp [mask] at e
  | cons c l =>
    obtain ⟨g,u⟩ := previous p e
    rw [noLeft] at d
    exact ⟨g,u.resolve_right (fun y => by rw [y.2] at d; contradiction)⟩

end Missing
end

end Tiles

end HP3D.Profile.Runs
