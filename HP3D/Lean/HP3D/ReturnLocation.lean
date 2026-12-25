module

public import HP3D.ReturnRigid

/-! Place an actual return on a face with a common donor set. Only the tested full columns are needed. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Layout
open Grid Lower FccHP

def translate (x z : ℤ) : Frame := ⟨pt x 0 z,false⟩

theorem coord (x z a b c : ℤ) :
    (translate x z).pos (pt a b c) = pt (x+a) b (z+c) := by
  apply Face.coords <;> simp [Frame.pos,translate]

def Full (free : ℤ → ℤ → Prop) (D : Finset Site) :=
  ∀ x z, free x z → ∀ v : ℤ, 0 ≤ v → v ≤ 2 → site (pt x v z) ∈ D

def reserved (r : Reservation) (p q : ℤ) : Set Cell := {w |
  r.zone (w 0) (w 2) ∧
  (w 2 = r.z → (w 0 = r.x → p ≤ w 1) ∧ (w 0 = r.x + 1 → q ≤ w 1)) ∧
  (w 2 ≠ r.z → 3 ≤ w 1)}

theorem translated (r : Reservation) {p q : ℤ} :
    ∀ w ∈ Face.Allowed p q r.route.backwardReach r.route.forwardReach,
      (translate r.x r.z).pos w ∈ reserved r p q := by
  rintro w ⟨x,l,h,i,j⟩
  simp [Frame.pos,translate,reserved,Reservation.zone,Reservation.covers]
  omega

theorem include_all {x z : ℤ} {free : ℤ → ℤ → Prop} {B D : Finset Site}
    (h : Join.Eligible free x z B) (d : Full free D) :
    (translate x z).carry B ⊆ D := by
  intro v hv
  obtain ⟨w,e,rfl⟩ := mem_image.mp hv
  obtain ⟨a,b,c,l,i,j,rfl⟩ := h w e
  rw [← Frame.coord,coord]
  exact d _ _ l _ i j

theorem locate {ι β : Type} {j : Join ι β} {a : ι → β} {x z : ℤ}
    {free : ℤ → ℤ → Prop} {w : Gaps} {p q : ℤ} {D : Finset Site}
    (g : j.Accurate a x z free) (e : j.Extras a x z free) (d : Full free D)
    (h : LocalPath.Ready w p q j.k j.plus j.hh) :
    ∃ u : ℕ, (u:ℝ) = j.cash a ∧ Built w (reserved (j.reserve a x z) p q)
      (pt x p z) (pt (x+1) q z) (30+10*j.k) ∅ D (w.length - positives w + u) := by
  obtain ⟨B,u,c,v,f⟩ := Join.physical g e h
  have s := (deliver f).transform (translate x z) (translated (j.reserve a x z))
  rw [coord,coord,add_zero,add_zero] at s
  exact ⟨u,v,s.mono (Set.Subset.refl _) le_rfl (empty_subset _) (include_all c d) le_rfl⟩

end Layout

end HP3D.Profile.Runs.Returns
