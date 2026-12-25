module

public import HP3D.StripSpine

/-! Price every H beyond the common bar by its links to the padded bar and to other such H sites. Successive sections pay each shared link once. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
variable {z : ℤ} {n m : ℕ} {A B : Finset Site}

def Extra (z : ℤ) (n : ℕ) (A : Finset Site) :=
  ∀ v ∈ A, ∃ p, site p = v ∧ z ≤ p 2 ∧ p 2 < z+n ∧ p 1 ≤ 0 ∧
    (p 1 < 0 ∨ p 0 < 0 ∨ 2 < p 0)

def mass (z : ℤ) (n : ℕ) (A : Finset Site) :=
  22*n + volume A + 2*links A (pad z n)

theorem Extra.off (h : Extra z n A) (w : ℤ) (k : ℕ) : Disjoint A (pad w k) := by
  apply disjoint_left.mpr
  intro x u v
  obtain ⟨p,rfl,_,_,i,j⟩ := h x u
  rw [pad_mem] at v
  omega

theorem Extra.add (h : Extra z n A) (g : Extra (z+n) m B) :
    Extra z (n+m) (A ∪ B) := by
  intro x e
  rcases mem_union.mp e with u|u
  · obtain ⟨p,rfl,a,b,c,d⟩ := h x u
    exact ⟨p,rfl,a,by omega,c,d⟩
  obtain ⟨p,rfl,a,b,c,d⟩ := g x u
  exact ⟨p,rfl,by omega,by omega,c,d⟩

theorem Extra.apart (h : Extra z n A) (g : Extra (z+n) m B) : Disjoint A B := by
  apply disjoint_left.mpr
  intro x u v
  obtain ⟨p,rfl,a,b,_⟩ := h x u
  obtain ⟨q,e,c,_⟩ := g _ v
  obtain rfl := site_injective e
  omega

theorem Extra.combine (h : Extra z n A) (g : Extra (z+n) m B) :
    mass z n A + mass (z+n) m B + 2*links A B ≤ mass z (n+m) (A ∪ B) := by
  have d := h.apart g
  have := links_mono (Subset.refl A)
    (show pad z n ⊆ pad z (n+m) from pad_grows le_rfl (by omega))
  have := links_mono (Subset.refl B)
    (show pad (z+n) m ⊆ pad z (n+m) from pad_grows (by omega) (by omega))
  unfold mass
  rw [volume_union d,links_union d]
  omega

theorem spine_size (z : ℤ) (n : ℕ) : (spine z n).card = 3*n := by
  induction n with
  | zero => simp [spine]
  | succ n ih =>
    have d : Disjoint (spine z n) (spine (z+n) 1) := by
      apply disjoint_left.mpr
      intro x u v
      obtain ⟨p,rfl⟩ := spine_site u
      rw [spine_mem] at u v
      omega
    have t : spine (z+n) 1 = Lower.bar 0 0 (z+n) 2 := by simp [spine]
    rw [spine_add,card_union_of_disjoint d,t,ih,Lower.bar,card_image_of_injective]
    · rw [card_range]; omega
    intro i j e
    have := congrFun (site_injective e) 0
    simp at this
    exact this
end

end HP3D.Profile.Runs.Strip
