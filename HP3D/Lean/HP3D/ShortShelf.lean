module

public import HP3D.ShortBack

/-! Climb the two endpoint columns to a fixed shelf. A direct descending diagonal allows the shortest cases. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Face
open Grid Lower FccHP

def column (x p y : ℤ) : Set Cell := {c | c 0 = x ∧ c 2 = 0 ∧ p ≤ c 1 ∧ c 1 ≤ y}

theorem coords (c : Cell) (x y z : ℤ) (a : c 0=x) (b : c 1=y) (d : c 2=z) :
    c = pt x y z := by
  funext i
  fin_cases i
  · exact a
  · exact b
  exact d

theorem column_path (x p y : ℤ) (k : ℕ) (h : p+k=y) :
    Wire (column x p y) (pt x p 0) (pt x y 0) k 1 := by
  let v := ray (pt x p 0) (pt 0 1 0)
  have a := rail (pt x p 0) vertical_dir
  refine ⟨v,⟨ray_zero ..,?_,?_,fun i _ => a.step i⟩,fun _ _ _ _ e => a.inj e,?_⟩
  · apply coords <;> simp [v,ray,h]
  · intro i hi
    simp [column,v,ray]
    omega
  exact steps_line _ _ _ (fun i _ => ray_step _ _ i)

theorem on_shelf {p q y z : ℤ} {i j : ℕ} {w : Gaps}
    (a : p+i=y) (b : q+((Lower.span w:ℤ)-j)=z) (e : i < j) (d : j ≤ Lower.span w)
    (bridge : Wire (roof 0 1 y z 0) (pt 0 y 0) (pt 1 z 0) (j-i) 5) :
    Through w p q true i j (pt 0 y 0) (pt 1 z 0) := by
  apply through (column_path _ _ _ _ a) bridge
    (flip (column_path _ _ _ _ (by push_cast [Nat.cast_sub d]; exact b))) e.le d _ _ _ (by decide)
  · intro c l r
    simp only [column,roof,top,Set.mem_union,Set.mem_ofPred] at l r
    apply coords <;> omega
  · intro c l r
    simp only [column,roof,top,Set.mem_union,Set.mem_ofPred] at l r
    apply coords <;> omega
  intro c h
  simp only [column,roof,top,Set.mem_union,Set.mem_ofPred] at h
  simp [corridor,Allowed]
  omega

theorem shelf {p q : ℤ} {i j : ℕ} {w : Gaps} (a : p+i=2)
    (b : q+((Lower.span w:ℤ)-j)=2) (e : i < j) (d : j ≤ Lower.span w) :
    Through w p q true i j (pt 0 2 0) (pt 1 2 0) :=
  on_shelf a b e d (wiring (across_rails 0 2 0).1 (by omega))

theorem diagonal {p q y : ℤ} {i : ℕ} {w : Gaps}
    (a : p+i=y+1) (b : q+((Lower.span w:ℤ)-(i+1:ℕ))=y) (d : i+1 ≤ Lower.span w) :
    Through w p q true i (i+1) (pt 0 (y+1) 0) (pt 1 y 0) := by
  apply on_shelf a b (by omega) d
  have h : Step (pt 0 (y+1) 0) (pt 1 y 0) := by simp [step_delta]; decide
  rw [show i+1-i=1 by omega]
  apply (Wire.edge h (step_ne h)).mono _ (by decide)
  rintro c (rfl|rfl)
  · exact .inl ⟨rfl,le_rfl,rfl⟩
  exact .inr ⟨rfl,le_rfl,rfl⟩

end Face

end HP3D.Profile.Runs.Returns
