module

public import HP3D.SkewRails

/-! Only the portions above the two extreme columns must be kept clear. All interior columns may be unbounded outwards. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


def region (z X : ℤ) (n : ℕ) (p q : ℤ) : Set Cell := {v |
  inside z v ∧ X ≤ col z v ∧ col z v < X+n ∧ 0 ≤ v 1 ∧
    (col z v=X → v 1 ≤ p) ∧ (col z v=X+n-1 → v 1 ≤ q)}

variable {z X p q r s : ℤ} {n m : ℕ} {v : Cell}

theorem bounds {l : List Bool} (h : v ∈ area l z X) :
    inside z v ∧ X ≤ col z v ∧ col z v < X+l.length ∧ 0 ≤ v 1 := by
  obtain ⟨i,e,rfl|⟨_,rfl⟩⟩ := area_mem.mp h <;>
    simp only [inside_foot,index,true_and] <;> simp [foot] <;> omega

theorem extremes {a : Bool} (h : v ∈ column z X a) :
    col z v=X ∧ v 1 ≤ top a := by
  rcases h with rfl|⟨rfl,rfl⟩ <;> simp only [index,true_and] <;> simp [foot,top]
  split_ifs <;> omega

theorem restrict (z X : ℤ) (n : ℕ) (a b : Bool) :
    area (ribbon n a b) z X ⊆ region z X (n+2) (top a) (top b) := by
  intro v e
  have h := bounds e
  rw [ribbon_size] at h
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  rw [ribbon,area_cons,area_append,List.length_replicate,area_cons,empty_area,
    Set.union_empty] at e
  rcases e with t|t|t
  · have := extremes t; omega
  · have d := bounds t
    rw [List.length_replicate] at d
    omega
  have := extremes t
  omega

theorem joint_left (l : v ∈ region z X n p q)
    (h : v ∈ rail z (X+n-1) q ∪ rail z (X+n) r) : v = foot z (X+n-1) q := by
  apply at_col l.1 <;> simp only [rail,region,Set.mem_union,Set.mem_ofPred_eq] at l h <;> omega

theorem joint_right (h : v ∈ region z X n p q ∪ (rail z (X+n-1) q ∪ rail z (X+n) r))
    (l : v ∈ region z (X+n) m r s) : v = foot z (X+n) r := by
  apply at_col l.1 <;> simp only [rail,region,Set.mem_union,Set.mem_ofPred_eq] at l h <;> omega

theorem grow (a : 2 ≤ n) (b : 2 ≤ m) (d : 0 ≤ q) (e : 0 ≤ r) :
    (region z X n p q ∪ (rail z (X+n-1) q ∪ rail z (X+n) r)) ∪ region z (X+n) m r s ⊆
      region z X (n+m) p s := by
  intro v h
  simp only [region,rail,inside,Set.mem_union,Set.mem_ofPred_eq,Nat.cast_add] at h ⊢
  omega

end HP3D.Profile.Runs.Skew
