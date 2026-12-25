module

public import HP3D.SixHalves

/-! All data needed from a half for the deletion inequality. Recover the same cardinalities and volume after translation or inversion. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows Missing
noncomputable section
namespace Prism

structure Side (w n : ℕ) (f : Bool) where
  B : Finset Site
  D : Finset Site
  C : Finset Site
  N : ℕ
  paid : ℕ
  pool : half w n f B
  holes : half w n f D
  clear : Disjoint D B
  sub : C ⊆ D
  top : ∀ x ∈ C, (FccHP.star x ∩ slab w n).card ≤ 9
  cost : 36*N ≤ 12*B.card + 3*C.card + paid

variable {ι : Type} [Fintype ι] {t : Sample} {s w n : ℕ} {f : Bool}
  {F : FaceRows ι t} {a : ι → Fin s}

def Fits.side (h : Fits w n f F a) : Side w n f where
  B := (place w f).carry (F.pool a)
  D := (place w f).carry (deleted F a)
  C := (place w f).carry (roof F a)
  N := MaskRows.size F
  paid := charges F
  pool := h.retained
  holes := h.missing
  clear := by
    apply disjoint_left.mpr
    intro x g d
    obtain ⟨u,k,rfl⟩ := mem_image.mp g
    obtain ⟨v,l,j⟩ := mem_image.mp d
    obtain rfl := (place w f).inject j
    exact disjoint_left.mp (pool_clear F a h.start) k l
  sub := image_subset_image (roof_sub F a)
  top := fun _ => h.cuts
  cost := by
    simp only [Frame.carry,card_image_of_injective _ (place w f).inject]
    exact cost_bound F a

theorem Fits.volume (h : Fits w n f F a) : Lower.volume h.side.D = Lower.volume (deleted F a) :=
  (place w f).count _ _

def combined (l : Side w n false) (r : Side w n true) := l.B ∪ r.B

theorem embed (l : Side w n false) (r : Side w n true) :
    volume (slab w n) + (volume l.D + volume r.D) + 72*(l.N+r.N) ≤
      volume (combined l r) + 24*(slab w n).card + 2*(l.paid+r.paid) := by
  have d : Disjoint (l.D ∪ r.D) (combined l r) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨l.clear,halves l.holes r.pool⟩,
        disjoint_union_right.mpr ⟨(halves l.pool r.holes).symm,r.clear⟩⟩
  have sub : l.D ∪ r.D ⊆ slab w n \ combined l r :=
    fun _ e => mem_sdiff.mpr ⟨union_subset l.holes.1 r.holes.1 e,disjoint_left.mp d e⟩
  have t := deletion (B:=combined l r) (union_subset l.pool.1 r.pool.1) sub
    (union_subset_union l.sub r.sub) (fun _ h => (mem_union.mp h).elim (l.top _) (r.top _))
  have k : (combined l r).card=l.B.card+r.B.card := card_union_of_disjoint (halves l.pool r.pool)
  rw [k,card_union_of_disjoint (Disjoint.mono l.sub r.sub (halves l.holes r.holes)),
    volume_union (halves l.holes r.holes)] at t
  have := l.cost
  have := r.cost
  omega

theorem bound (l : Side w n false) (r : Side w n true) :
    33*(l.N+r.N) + (volume l.D + volume r.D) ≤ volume (combined l r) +
      2*(l.paid+r.paid) + 132*(w+n) + 39*(2*(w*n)-(l.N+r.N)) := by
  have h := embed l r
  rw [count] at h
  have := bulk w n
  omega

end Prism
end

end Tiles

end HP3D.Profile.Runs
