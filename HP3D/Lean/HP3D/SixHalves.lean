module

public import HP3D.SixBulk

/-! Place the positive face by translation and the negative face by central inversion. Both have the same physical x and z bounds. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows Missing
noncomputable section
namespace Prism

def place (w : ℕ) (f : Bool) : Frame :=
  if f then ⟨pt 0 1 0,false⟩ else ⟨pt ((w:ℤ)-1) 0 0,true⟩

def sign (f : Bool) (z : ℤ) := if f then z else -z

def half (w n : ℕ) (f : Bool) (A : Finset Site) :=
  A ⊆ slab w n ∧ ∀ u ∈ A, if f then 1 ≤ cell u 1 else cell u 1 ≤ 0

variable {w n : ℕ} {f : Bool} {A B : Finset Site}

theorem halves (a : half w n false A) (b : half w n true B) : Disjoint A B := by
  apply disjoint_left.mpr
  intro u e h
  have l : cell u 1 ≤ 0 := a.2 _ e
  have r : 1 ≤ cell u 1 := b.2 _ h
  omega

variable {ι : Type} {t : Sample} {s : ℕ}

structure Fits (w n : ℕ) (f : Bool) (F : FaceRows ι t) (a : ι → Fin s) : Prop where
  start : ∀ i, (F.panel i).x=0
  room : ∀ i, (a i).val+(F.panel i).line.len ≤ w
  height : ∀ i, 0 ≤ sign f (F.level i) ∧ sign f (F.level i) < n

variable {F : FaceRows ι t} {a : ι → Fin s} {i : ι} {x : Site}

def belongs (F : FaceRows ι t) (a : ι → Fin s) (i : ι) (x : Site) :=
  InRow (a i).val (F.level i) (F.panel i).line.len x

theorem Fits.image (h : Fits w n f F a) (u : belongs F a i x) :
    let p := (place w f).pos (cell x)
    site p ∈ slab w n ∧ (if f then 1 ≤ p 1 else p 1 ≤ 0) ∧
      (cell x 1=2 → p 1= -2 ∨ p 1=3) := by
  obtain ⟨_,b,c,d,e,g⟩ := u
  have r := h.room i
  have z := h.height i
  dsimp only
  rw [Prism.mem]
  cases f <;> simp [sign,place,Frame.pos] at z ⊢ <;> omega

theorem Fits.board (h : Fits w n f F a) (v : ∀ x ∈ A, ∃ i, belongs F a i x) :
    half w n f ((place w f).carry A) := by
  have m (y : Site) (e : y ∈ (place w f).carry A) :
      y ∈ slab w n ∧ (if f then 1 ≤ cell y 1 else cell y 1 ≤ 0) := by
    obtain ⟨x,d,rfl⟩ := mem_image.mp e
    obtain ⟨i,r⟩ := v _ d
    have t := h.image r
    rw [← r.1,← Frame.coord,cell_site]
    exact ⟨t.1,t.2.1⟩
  exact ⟨fun y e => (m y e).1,fun y e => (m y e).2⟩

variable [Fintype ι]

theorem Fits.retained (h : Fits w n f F a) : half w n f ((place w f).carry (F.pool a)) := by
  apply h.board
  intro x e
  obtain ⟨j,_,d⟩ := mem_biUnion.mp e
  rw [Panel.left,h.start,zero_add] at d
  exact ⟨j,kept_loc d⟩

theorem Fits.missing (h : Fits w n f F a) :
    half w n f ((place w f).carry (deleted F a)) := by
  apply h.board
  intro x e
  obtain ⟨j,_,d⟩ := mem_biUnion.mp e
  exact ⟨j,hole_loc d⟩

theorem Fits.cuts (h : Fits w n f F a) (e : x ∈ (place w f).carry (roof F a)) :
    (FccHP.star x ∩ slab w n).card ≤ 9 := by
  obtain ⟨u,g,rfl⟩ := mem_image.mp e
  obtain ⟨j,_,m⟩ := mem_biUnion.mp g
  obtain ⟨r,k⟩ := layer_loc m
  rw [← Line.length] at r
  rw [← r.1,← Frame.coord]
  exact outside ((h.image (i:=j) r).2.2 k)

end Prism
end

end Tiles

end HP3D.Profile.Runs
