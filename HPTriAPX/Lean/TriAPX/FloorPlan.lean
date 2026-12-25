module
public import TriAPX.FloorDisks

/-! A complete Plan for unrestricted folds on the generated word.
The remaining timing premises use the near-to-far insert only. -/
@[expose] public section
namespace TriAPX.Patch.Anchors.Insert.Disks
open Slots Triples
variable {k n : ℕ} {S : GuardScale k} {A : Anchors S} {I : A.Insert}
    {D : DiskLabels} {C : D.Catalog} {M m T q : ℤ} (U : I.Disks C)

structure FloorData (U : I.Disks C) (n : ℕ) (M m T q : ℤ) where
  run : I.Run n M T q
  bank : 200*n ≤ k
  sizes : FloorScale S.E S.R M m T q
  small : 10^5 * ceilRoot (D.error*M) < T
  early : ∀ x, U.first x + (C.text x).s ≤ run.cut

namespace FloorData
variable {U} (F : U.FloorData n M m T q)

def plan : Plan U.valid.host.word where
  total := n
  k := k
  s := U.valid.host.s
  E := S.E
  R := S.R
  M := M
  m := m
  T := T
  q := q
  e := D.error
  cap := U.valid.host.spelling.isolated
  odd := U.valid.host.spelling.odd
  tail := U.valid.host.spelling.tailed
  U := U.valid.roof
  W := U.wall true
  V := U.wall false
  floor := F.run.floor U.anchors
  sz := U.valid.sized
  sizes := F.sizes
  small := F.small
  guards := F.bank
  front := U.located true
  rear := U.located false

theorem zone (x : C.Id) : F.plan.zone (U.item x) :=
  U.inZone F.run (F.early x)

variable {f : Fold U.valid.host.word}

theorem scene (small : ceiling U.valid.host.word - f.score < n) :
    ∃ d, U.valid.recover f = some d ∧ F.plan.Scene d := by
  have g := F.bank
  obtain ⟨d,got,_⟩ := U.valid.registered (f := f) (by omega)
  have h : deficit f < 2*n := by rw [U.valid.host.loss Inlay.even f]; omega
  exact ⟨d,got,F.plan.scene got h⟩

include F in
theorem band (small : ceiling U.valid.host.word - f.score < n) :
    ∃ d, U.valid.recover f = some d ∧ U.valid.roof.Recovered d S.E S.R ∧
      ∀ x : C.Id, (U.item x).good f →
        ∃ B, (U.item x).decode U.valid.host.spelling.isolated f = some B ∧
          ∀ z ∈ B.circuit.disk, inBand M m (d.chart S.E S.R z).2 := by
  obtain ⟨d,got,h⟩ := F.scene small
  refine ⟨d,got,h.frame,?_⟩
  intro x good
  obtain ⟨B,g⟩ := ((U.item x).decode_iff F.plan.cap).mp good
  have c := (U.item x).decoded F.plan.cap F.plan.tail g
  exact ⟨B,g,h.band (F.zone x) (U.allDisks.sized x.1 x.2) c⟩

end FloorData
end TriAPX.Patch.Anchors.Insert.Disks
