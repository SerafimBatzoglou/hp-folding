module
public import TriAPX.PatchIntervals

/-! The generated frame data suffice for the deterministic recovery
algorithm on any low-deficit fold. No drawing is needed here. -/
@[expose] public section
namespace TriAPX.Patch.Timing.Fits
open Slots Triples
variable {k : ℕ} {S : GuardScale k} {T : Timing S} {D : DiskLabels} {C : D.Catalog}
  {α : Type} [Fintype α] {L : DiskLabels.Layout C α} (h : T.Fits L)

abbrev host := (h.space.full S).host
def roof := h.space.roof S

theorem sized : h.roof.Sized S.E S.R :=
  h.space.sized S T.W T.entry T.rim T.swept

def recover (f : Fold h.host.word) :=
  h.roof.recover h.host.spelling.isolated h.host.spelling.odd h.host.spelling.tailed f

theorem registered {f : Fold h.host.word} (small : 44*(ceiling h.host.word-f.score) < k) :
    ∃ d, h.recover f = some d ∧ h.roof.Recovered d S.E S.R := by
  have g : 22*deficit f < k := by
    rw [h.host.loss Inlay.even f]
    omega
  exact h.roof.obtain_data h.host.spelling.isolated h.host.spelling.odd
    h.host.spelling.tailed h.sized g

theorem from_solution {f : Fold h.host.word} (n : ℕ) (size : k = 200*n)
    (small : ceiling h.host.word - f.score < n) :
    ∃ d, h.recover f = some d ∧ h.roof.Recovered d S.E S.R :=
  h.registered (by omega)

end TriAPX.Patch.Timing.Fits
