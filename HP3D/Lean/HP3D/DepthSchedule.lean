module

public import HP3D.DepthPorts

/-! Reserve equal margins around any ordered family of words. Extend each word on both sides using the actual input gaps. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


variable {n B P : ℕ} {b : Gaps} {u : Fin n → Gaps}

structure Schedule (u : Fin n → Gaps) (B P : ℕ) (b : Gaps) : Prop where
  size : b.length+1=n*B
  place : ∀ i, ∃ x y : Gaps, b=x++u i++y ∧
    i.val*B+P ≤ x.length ∧ x.length+(u i).length+P ≤ (i.val+1)*B

theorem Schedule.extend (g : Schedule u B P b) {k : ℕ} (h : k+1 ≤ P) :
    ∃ l r : Fin n → Gaps, (∀ i, (l i).length=k ∧ (r i).length=k) ∧
      Schedule (fun i => l i++u i++r i) B (P-k) b := by
  choose x y e a d using g.place
  have big (i : Fin n) : k ≤ (x i).length ∧ k ≤ (y i).length := by
    have := a i
    have := d i
    have t := g.size
    rw [e i,List.length_append,List.length_append] at t
    have := Nat.mul_le_mul_right B (show i.val+1 ≤ n from i.isLt)
    omega
  let l i := (x i).drop ((x i).length-k)
  let r i := (y i).take k
  refine ⟨l,r,?_,g.size,?_⟩
  · intro i
    have := big i
    simp [l,r]
    omega
  intro i
  have := big i
  have := a i
  have := d i
  refine ⟨(x i).take ((x i).length-k),(y i).drop k,?_,?_⟩
  · rw [e i]
    unfold l r
    simp only [List.append_assoc,← List.append_assoc (List.take _ _) (List.drop _ _) _,
      List.take_append_drop]
  simp [l,r]
  omega

end HP3D.Profile.Runs.Depth
