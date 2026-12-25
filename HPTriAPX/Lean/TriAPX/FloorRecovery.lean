module
public import TriAPX.CatalogApart

/-! One deterministic roof, two anchor lists, and all local levels.
Each surviving disk uses the actual scan, in a single common chart. -/
@[expose] public section
namespace TriAPX.Patch.Anchors.Insert.Disks
open Slots Finset Triples
variable {k n : ℕ} {S : GuardScale k} {A : Anchors S} {I : A.Insert}
    {D : DiskLabels} {C : D.Catalog} {M m T q : ℤ} {U : I.Disks C}

theorem apart {x y : C.Id} (ne : x ≠ y) {f : Fold U.valid.host.word} {P Q : ContactPair f}
    (h : (U.item x).decode U.valid.host.spelling.isolated f = some P)
    (g : (U.item y).decode U.valid.host.spelling.isolated f = some Q) :
    Disjoint P.circuit.disk Q.circuit.disk :=
  U.allDisks.apart ne
    ((U.item x).decoded _ U.valid.host.spelling.tailed h)
    ((U.item y).decoded _ U.valid.host.spelling.tailed g)

theorem kept {w : Word} {p : ℕ} (L : Level w p) {f : Fold w} (i : Fin L.n)
    (h : i ∉ L.bad f) : (L.item i).good f := by
  by_contra e
  exact h (mem_filter.mpr ⟨mem_univ _,e⟩)

namespace FloorData
variable (F : U.FloorData n M m T q)
include F

theorem simultaneous (f : Fold U.valid.host.word)
    (small : ceiling U.valid.host.word-f.score < n)
    (counts : Fin D.levels → ℕ) (density : ∀ h, C.count h ≤ 242*counts h) :
    ∃ d, U.valid.recover f = some d ∧ U.valid.roof.Recovered d S.E S.R ∧
      ((U.wall true).bad f).card+((U.wall false).bad f).card ≤
        30*(ceiling U.valid.host.word-f.score) ∧
      ∀ h, ∃ lost : Finset (Fin (C.count h)),
        lost.card * D.period ≤ 22*(ceiling U.valid.host.word-f.score)*D.period + 968*counts h ∧
        ∀ i ∉ lost, ∃ B, (U.item ⟨h,i⟩).decode U.valid.host.spelling.isolated f = some B ∧
          (B.circuit.len : ℤ) ≤ 6*C.radius h i+D.error ∧
          3*(C.radius h i)^2-D.error*C.radius h i ≤ (B.circuit.disk.card : ℤ) ∧
          ball (B.circuit.readCenter (C.radius h i))
            (C.radius h i-10000*ceilRoot (D.error*C.radius h i)) ⊆ B.circuit.openSites ∧
          B.circuit.disk ⊆ ball (B.circuit.readCenter (C.radius h i))
            (C.radius h i+16*ceilRoot (D.error*C.radius h i)) ∧
          ∀ z ∈ B.circuit.disk, inBand M m (d.chart S.E S.R z).2 := by
  obtain ⟨d,got,scene⟩ := F.scene small
  have a := U.damage scene.frame
  rw [U.valid.host.loss Inlay.even f] at a
  refine ⟨d,got,scene.frame,by omega,?_⟩
  intro h
  refine ⟨U.allDisks.series.missed h f,U.allDisks.damage h f (density h),?_⟩
  intro i alive
  have ok : (U.item ⟨h,i⟩).good f := kept (U.allDisks.series.level h) i alive
  obtain ⟨B,b⟩ := ((U.item ⟨h,i⟩).decode_iff F.plan.cap).mp ok
  have c := (U.item ⟨h,i⟩).decoded F.plan.cap F.plan.tail b
  have sz := U.allDisks.sized h i
  have g := c.shape F.plan.cap sz
  exact ⟨B,b,c.perimeter F.plan.cap sz,c.mass F.plan.cap sz,g.1,g.2,
    scene.band (F.zone ⟨h,i⟩) sz c⟩

end FloorData
end TriAPX.Patch.Anchors.Insert.Disks
