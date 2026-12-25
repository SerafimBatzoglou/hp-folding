module

public import HP3D.DepthJoint

/-! Descend to a fixed endpoint level in the empty column beside a run. The adapter consumes any prescribed number of steps at least the starting height. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Returns.Face

def adapter (x u p z : ℤ) := roof x u 1 p z

theorem rise (x p z : ℤ) (h : 1 ≤ p) :
    Wire (Tiles.post x z 1 (p.toNat)) (pt x 1 z) (pt x p z) (p-1).toNat 1 := by
  apply Pads.finite vertical_dir
  · apply extCell <;> simp [ray]; omega
  intro i hi
  simp [Tiles.post,ray]
  omega

theorem adapt (x u p z : ℤ) (e : u=x+1 ∨ x=u+1) (h : 1 ≤ p)
    {n : ℕ} (l : p ≤ n) :
    Wire (adapter x u p z) (pt x 1 z) (pt u p z) n 6 := by
  have a : Routes (pt x p z) (pt u p z) (roof x u p p z) := by
    rcases e with rfl|rfl
    · exact (across_rails ..).1
    rw [roof,Set.union_comm]
    exact (across_rails ..).2
  have v := wiring a (show 0 < n-(p-1).toNat by omega)
  have g := (rise x p z h).append v (by
    rintro w ⟨r,t,b,c⟩ (⟨_,d,_⟩|⟨d,_,_⟩)
    · exact extCell r (by rw [py]; omega) t
    omega)
  rw [Nat.add_sub_cancel' (show (p-1).toNat ≤ n by omega)] at g
  refine g.mono ?_ (by decide)
  rintro w (f|f|f)
  · exact .inl ⟨f.1,f.2.2.1,f.2.1⟩
  · exact .inl ⟨f.1,h.trans f.2.1,f.2.2⟩
  exact .inr f

variable {w : Gaps} {k : ℕ}

theorem adapt_start (r : Row k) (x z : ℤ) (d : k ≤ 20) (g : 20 ≤ w.length) :
    Built w (adapter (x-1) x r.first z) (pt (x-1) 1 z) (pt x r.first z) 6 ∅
      (r.sites x z) 0 := by
  have := Sweep.span_le w
  have := r.ends
  exact keep ((endpoints w (adapt _ _ _ _ (.inl (by omega)) r.ends.1 (by omega))).mono
    (Set.Subset.refl _) le_rfl (empty_subset _)) _

theorem adapt_end (r : Row k) (x z : ℤ) (d : k ≤ 20) (g : 20 ≤ w.length) :
    Built w (adapter (x+r.len) (x+r.len-1) r.final z)
      (pt (x+r.len-1) r.final z) (pt (x+r.len) 1 z) 6 ∅ (r.sites x z) 0 := by
  have := Sweep.span_le w
  have := r.ends
  exact keep ((endpoints w (flip (adapt _ _ _ _ (.inr (by omega)) r.ends.2.2.1
    (by omega)))).mono (Set.Subset.refl _) le_rfl (empty_subset _)) _

end HP3D.Profile.Runs.Depth
