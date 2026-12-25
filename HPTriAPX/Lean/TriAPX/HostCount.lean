module
public import TriAPX.HostSeries

/-! Count the resulting paired identifiers, including reversed and
potentially released occurrences, in the actual joint spelling. -/
@[expose] public section
namespace TriAPX.DiskLabels.Layout
open Triples
variable {D : DiskLabels} {C : Catalog D} {α : Type} [Fintype α] (L : Layout C α)
  {n N q : ℕ}

def counts (ne : 1 ≤ n) (cols : N ≤ 147*n) (rows : q ≤ 47*n+1)
    (outside : Fintype.card α = 11*(200*n)+(N+q+2*(100*n)))
    (inside : ∑ h, C.count h = N+95*n) : L.host.Inventory n D.bound where
  N := N
  q := q
  ne := ne
  columns := cols
  rows := rows
  tags := L.tags
  size := by
    rw [inventory,inside,outside,tripleCount]
    omega

theorem linear (ne : 1 ≤ n) (cols : N ≤ 147*n) (rows : q ≤ 47*n+1)
    (outside : Fintype.card α = 11*(200*n)+(N+q+2*(100*n)))
    (inside : ∑ h, C.count h = N+95*n) :
    0 < ceiling L.host.word ∧ ceiling L.host.word ≤ upperRate D.bound*n :=
  ⟨(L.counts ne cols rows outside inside).nonzero,(L.counts ne cols rows outside inside).linear⟩

end TriAPX.DiskLabels.Layout
