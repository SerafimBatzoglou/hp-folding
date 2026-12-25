module

public import HP3D.StripVolume

/-! A fixed pair of columns above the top plane absorbs either parity and arbitrarily many unused beads between the two sides. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


def crown := {v : Cell | v = pt 0 0 0 ∨ v = pt 2 1 0 ∨
  (0 ≤ v 0 ∧ v 0 ≤ 2 ∧ 0 < v 2)}

theorem arch {n : ℕ} (e : 5 ≤ n) :
    Wire crown (pt 0 0 0) (pt 2 1 0) n 7 := by
  have p : Ports (pt 0 0 1) (pt 0 1 1) (pt 0 0 1) :=
    ⟨by unfold Step Adj; decide,by unfold Step Adj; decide,
      .inl (by unfold Step Adj; decide),ray_apart 1 (by decide) rfl⟩
  have i : Wire {u : Cell | u 0 = 0 ∧ 0 < u 2}
      (pt 0 0 1) (pt 0 1 1) (n-4) 3 := by
    apply (p.connect _ (by omega)).mono _ le_rfl
    rintro _ (⟨t,rfl⟩|⟨t,rfl⟩) <;> simp [ray] <;> omega
  have j : Wire {u : Cell | 0 ≤ u 0 ∧ u 0 ≤ 2 ∧ u 1=1 ∧ u 2=1}
      (pt 0 1 1) (pt 2 1 1) 2 2 := by
    apply (via (a:=pt 1 1 1) (by unfold Step Adj; decide) (by unfold Step Adj; decide)
      (by intro h; have := congrFun h 0; simp at this)).mono _ le_rfl
    rintro w (rfl|rfl|rfl) <;> simp
  have v := i.append j (by
    rintro w ⟨a,_⟩ ⟨_,_,b,c⟩
    exact extCell a b c)
  have u := enter_exit v (x:=pt 0 0 0) (y:=pt 2 1 0)
    (by unfold Step Adj; decide) (by unfold Step Adj; decide)
    (by intro h; have := congrFun h 0; simp at this) (by simp) (by simp)
  rw [show n-4+2+2=n by omega] at u
  apply u.mono _ le_rfl
  rintro w (rfl|rfl|⟨a,b⟩|⟨a,b,_,c⟩)
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨by omega,by omega,b⟩)
  exact .inr (.inr ⟨a,b,by omega⟩)

end HP3D.Profile.Runs.Strip
