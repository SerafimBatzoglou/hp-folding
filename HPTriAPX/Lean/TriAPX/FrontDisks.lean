module
public import TriAPX.FrontDrawing

/-! The lower and upper arguments now concern the same word. Every
near-saturating fold has two disjoint large disks, independently of
the path chosen for a positive drawing. -/
@[expose] public section
namespace TriAPX.DiskLabels.Layout
open Slots Triples
variable {k : ℕ} {D : DiskLabels} {C : Catalog D} {α : Type} [Fintype α]
  (L : Layout C α) (S : GuardScale k)

theorem disks (high : ∀ a, 64 < L.outer.tag a) {f : Fold (L.addFrames S).host.word}
    (small : 44*(ceiling (L.addFrames S).host.word - f.score) < k) :
    ∃ P Q : ContactPair f,
      (L.front S high).first.frame.Captured P ∧ (L.front S high).second.frame.Captured Q ∧
      Disjoint P.circuit.disk Q.circuit.disk ∧
      ball (P.circuit.center S.R) (S.R-10000*ceilRoot (S.E*S.R)) ⊆ P.circuit.openSites ∧
      ball (Q.circuit.center S.R) (S.R-10000*ceilRoot (S.E*S.R)) ⊆ Q.circuit.openSites := by
  have h : 22*deficit f < k := by
    rw [(L.addFrames S).host.loss Inlay.even f]
    omega
  let F := L.front S high
  obtain ⟨P,p,_,a,_⟩ := F.first.forced h
  obtain ⟨Q,q,_,b,_⟩ := F.second.forced h
  have ord : F.first.frame.finish < F.second.frame.start :=
    F.first.extent.2.2.trans_lt (F.ordered.trans_le F.second.extent.1)
  exact ⟨P,Q,p,q,p.separate q (L.addFrames S).host.spelling.tailed ord,a,b⟩

def assembled {n N q : ℕ} (ne : 1 ≤ n) (columns : N ≤ 147*n) (rows : q ≤ 47*n+1)
    (bank : k = 200*n) (patches : Fintype.card α = 3*k+N+q+2*(100*n))
    (count : ∑ h, C.count h = N+95*n) : (L.addFrames S).host.Inventory n D.bound where
  N := N
  q := q
  ne := ne
  columns := columns
  rows := rows
  size := by
    rw [triples,patches,count]
    unfold tripleCount
    omega
  tags := (L.addFrames S).tags

end TriAPX.DiskLabels.Layout
