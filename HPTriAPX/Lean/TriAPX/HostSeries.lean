module
public import TriAPX.Catalog

/-! Generate the joint spelling and its level lists together.
Nonlocal triples are kept in their prescribed positions. -/
@[expose] public section
namespace TriAPX.DiskLabels
open Slots Triples
variable {D : DiskLabels} {C : Catalog D} {α : Type}

structure Layout (C : Catalog D) (α : Type) where
  outer : Triples (α × Bool)
  paired : outer.Paired
  low : ∀ a, outer.tag a ≤ D.base
  start : C.Id → ℕ
  rev : C.Id → Bool
  fits : ∀ x, start x + (C.text x).s ≤ outer.s
  clear : ∀ a x, outer.pos a+4*outer.tag a+6 < start x ∨ start x+(C.text x).s < outer.pos a
  disjoint : ∀ x y, x ≠ y → start x+(C.text x).s ≤ start y ∨ start y+(C.text y).s ≤ start x
  ordered : ∀ h (i j : Fin (C.count h)), i.val < j.val →
    start ⟨h,i⟩+(C.text ⟨h,i⟩).s < start ⟨h,j⟩

namespace Layout
variable (L : Layout C α)

def inlay : Inlay α C.Id (Fin (4*1)) where
  outer := L.outer
  part := C.text
  start := L.start
  rev := L.rev
  buffer x := (C.disk x).buffered
  fits := L.fits
  clear := L.clear
  order := L.disjoint

abbrev host := L.inlay.host

theorem same : L.host.Paired :=
  L.inlay.paired L.paired (fun x => (C.disk x).slide_paired)

def series : D.Series L.host where
  count := C.count
  disk h i := C.disk ⟨h,i⟩
  rack h i := C.rack_eq ⟨h,i⟩
  entry h i := L.inlay.insert ⟨h,i⟩
  order := L.ordered
  cover := by
    rintro ⟨a|⟨⟨h,i⟩,b⟩,t⟩ g
    · exact ((L.low (a,t)).not_gt g).elim
    exact ⟨h,i,(b,t),rfl⟩

theorem tags : ∀ a, L.host.tag a ≤ D.bound := L.series.tags

theorem scale (h : Fin D.levels) (i : Fin (C.count h)) :
    10^18*D.error ≤ (C.disk ⟨h,i⟩).S.R := by
  rw [C.radius_eq]
  exact C.large h i

variable [Fintype α]

theorem sized (h : Fin D.levels) (i : Fin (C.count h)) :
    (L.series.item h i).Sized D.error (C.radius h i) := by
  have e := L.series.sized h i (scale h i)
  have u : L.series.radius h i = C.radius h i := C.radius_eq ⟨h,i⟩
  rwa [u] at e

theorem inventory :
    Fintype.card (Inlay.Key α C.Id (Fin (4*1)) × Bool) =
      2*Fintype.card α + 8*∑ h, C.count h := by
  rw [Inlay.count,C.card,Fintype.card_fin]
  omega

theorem damage (h : Fin D.levels) (f : Fold L.host.word) {n : ℕ}
    (density : C.count h ≤ 242*n) :
    (L.series.missed h f).card * D.period ≤ 22*(ceiling L.host.word-f.score)*D.period + 968*n :=
  L.series.mass h f density Inlay.even

end Layout
end TriAPX.DiskLabels
