module

public import HP3D.SkewRegion

/-! Connect consecutive runs by a prescribed nonempty gap word. A completed row has fixed end heights and is valid at every integral shift. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


theorem used_cell {l : List Bool} {z X : ℤ} {v : Site} (g : v ∈ used l z X) :
    site (cell v)=v := by
  obtain ⟨i,_,rfl|⟨_,rfl⟩⟩ := mem_used.mp g <;> rw [cell_site]

theorem used_append (l u : List Bool) (z X : ℤ) :
    used (l++u) z X = used l z X ∪ used u z (X+l.length) := by
  ext v
  by_cases e : site (cell v)=v
  · rw [← e,mem_union]
    change cell v ∈ area (l++u) z X ↔ cell v ∈ area l z X ∪ area u z (X+l.length)
    rw [area_append]
  rw [mem_union]
  exact iff_of_false (fun h => e (used_cell h)) (by rintro (h|h) <;> exact e (used_cell h))

structure Row (l : List Bool) (w : Gaps) (p q : ℤ) : Prop where
  wide : 2 ≤ l.length
  ends : 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1
  walk : ∀ z X : ℤ, Lower.Placed w (region z X l.length p q) (foot z X p)
    (foot z (X+l.length-1) q) (6*w.length) (used l z X)

theorem row (r : Bool) {m : ℕ} (h : 2 ≤ m) :
    Row (piece r m) (solid m) (top (left r m)) (top (right r m)) := by
  have y (b : Bool) : 0 ≤ top b ∧ top b ≤ 1 := by cases b <;> decide
  refine ⟨by rw [(shape ..).1]; omega,⟨(y _).1,(y _).2,y _⟩,?_⟩
  intro z X
  obtain ⟨_,D,b,c⟩ := piece_fill r h z X
  rw [(shape ..).1]
  rw [width,ite_eq_left (show nonsingle m from decide_eq_true h)] at b
  refine b.mono ?_ (by simp [solid]; omega) ?_
  · cases r <;> exact restrict ..
  intro u t
  rw [← used_cell t]
  exact c _ (show cell u ∈ area (piece r m) z X by rw [area,Set.mem_ofPred_eq,used_cell t]; exact t)

variable {l u : List Bool} {a b w : Gaps} {p q r s : ℤ}

theorem Row.join (x : Row l a p q) (y : Row u b r s) (h : 2 ≤ Lower.span w) :
    Row (l++u) (a++w++b) p s := by
  obtain ⟨i,g,c⟩ := x
  obtain ⟨j,f,t⟩ := y
  have ne : 0 < w.length := by
    cases w
    · simp [Lower.span,body] at h
    simp
  refine ⟨by rw [List.length_append]; omega,by omega,?_⟩
  intro z X
  have d := wire (p:=q) (q:=r) z (X+l.length-1) h (by omega)
  rw [sub_add_cancel] at d
  have v := (c z X).append (endpoints w d) (fun _ => joint_left)
  have k := v.append (t z (X+l.length)) (fun _ => joint_right)
  rw [List.length_append,Nat.cast_add,← add_assoc X,used_append]
  apply k.mono (grow i j (by omega) (by omega))
  · rw [List.length_append,List.length_append]; omega
  exact union_subset_union subset_union_left (Subset.refl _)

end HP3D.Profile.Runs.Skew
