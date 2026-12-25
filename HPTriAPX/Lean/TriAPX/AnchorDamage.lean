module
public import TriAPX.AnchorLocated

/-! Simultaneous anchor loss for the assembled word. Neither the
choice of guard contacts nor the choice of a fold is restricted. -/
@[expose] public section
namespace TriAPX.Patch.Anchors.Insert.Disks
open Slots Triples
variable {k : ℕ} {S : GuardScale k} {A : Anchors S} {I : A.Insert}
  {D : DiskLabels} {C : D.Catalog} (U : I.Disks C)

def wall (f : Bool) := U.anchors.wall f

theorem located (f : Bool) : (U.wall f).Located U.valid.roof S.E S.R :=
  U.anchors.located (U.valid.space.placed S) (U.valid.space.aligned S) U.valid.roof rfl rfl f

theorem damage {f : Fold U.valid.host.word} {d : RoofData f}
    (r : U.valid.roof.Recovered d S.E S.R) :
    3*(((U.wall true).bad f).card+((U.wall false).bad f).card) ≤ 44*deficit f :=
  Wall.damage ((U.located true).fits r) ((U.located false).fits r) rfl rfl
    U.valid.host.spelling.isolated U.valid.host.spelling.odd U.valid.host.spelling.tailed
    (Scale.of_size S.scales.1 S.scales.2.1) r.lower r.map

theorem registered {f : Fold U.valid.host.word} (small : 44*(ceiling U.valid.host.word-f.score) < k) :
    ∃ d, U.valid.recover f = some d ∧ U.valid.roof.Recovered d S.E S.R ∧
    ((U.wall true).bad f).card+((U.wall false).bad f).card ≤
      30*(ceiling U.valid.host.word-f.score) := by
  obtain ⟨d,e,r⟩ := U.valid.registered small
  have h := U.damage r
  rw [U.valid.host.loss Inlay.even f] at h
  exact ⟨d,e,r,by omega⟩

def inventory {n N q : ℕ} (ne : 1 ≤ n) (columns : N ≤ 147*n) (rows : q ≤ 47*n+1)
    (bank : k = 200*n) (anchors : A.n true+A.n false = N+q+2*(100*n))
    (count : ∑ h, C.count h = N+95*n) : U.valid.host.Inventory n D.bound :=
  U.valid.space.inventory S ne columns rows bank (by
    rw [show Fintype.card A.Key = A.n true+A.n false by
      simp [Key,Fintype.card_sigma]]
    exact anchors) count

end TriAPX.Patch.Anchors.Insert.Disks
