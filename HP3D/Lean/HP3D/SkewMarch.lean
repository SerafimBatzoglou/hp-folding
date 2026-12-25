module

public import HP3D.SkewParse

/-! Move along a band at a fixed level using a straight run of distance-two steps and at most one extra step. The number of segments is independent of the margin. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


def segmentOf (z p X Y : ℤ) := {v : Cell |
  inside z v ∧ min X Y ≤ col z v ∧ col z v ≤ max X Y ∧ v 1=p}

theorem stride (z p X : ℤ) (n : ℕ) :
    Wire (segmentOf z p X (X+2*n)) (foot z X p) (foot z (X+2*n) p) n 1 := by
  apply Pads.finite (d:=pt 1 0 (-1)) (by unfold Step Adj; decide)
  · apply extCell <;> simp [ray,foot] <;> omega
  intro i h
  simp [segmentOf,ray,inside,col,foot]
  omega

variable {z p X Y : ℤ}

theorem progress (z p : ℤ) (h : X ≤ Y) :
    ∃ n : ℕ, n ≤ (Y-X).toNat ∧
      Wire (segmentOf z p X Y) (foot z X p) (foot z Y p) n 2 := by
  let k := ((Y-X)/2).toNat
  rcases show Y=X+2*k ∨ Y=X+1+2*k by unfold k; omega with e|e
  · exact ⟨k,by omega,by rw [e]; exact (stride ..).mono (Set.Subset.refl _) (by decide)⟩
  have v := Returns.Face.tack (stride z p (X+1) k) (neighbor ..)
    (by simp [segmentOf])
  refine ⟨1+k,by omega,?_⟩
  rw [e]
  apply v.mono _ le_rfl
  rintro w (rfl|w)
  · simp [segmentOf,show foot z X p 1=p from rfl]
  simp only [segmentOf,Set.mem_ofPred_eq,inside] at w ⊢
  omega

theorem march (z p X Y : ℤ) :
    ∃ n : ℕ, n ≤ Pads.lengthX X Y ∧
      Wire (segmentOf z p X Y) (foot z X p) (foot z Y p) n 2 := by
  unfold Pads.lengthX
  rcases le_total X Y with e|e
  · obtain ⟨n,d,g⟩ := progress z p e
    exact ⟨n,by omega,g⟩
  obtain ⟨n,d,g⟩ := progress z p e
  rw [show segmentOf z p X Y=segmentOf z p Y X by simp [segmentOf,min_comm,max_comm]]
  exact ⟨n,by omega,Returns.Face.flip g⟩

end HP3D.Profile.Runs.Skew
