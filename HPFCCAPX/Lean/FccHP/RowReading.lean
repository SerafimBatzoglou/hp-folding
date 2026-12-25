module

public import FccHP.ReadStep

/-! A turn at the very first row reads from the opposite arm of
the initial post. Later rows can read in both directions from
the existing channel. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T} {s : ℕ}

def Entry (f : Fold w) (L : Alphabet q k M) (R T : ℕ) (v : Site) (n : ℕ)
    (P : ℕ → f.Post L R T) :=
  ∃ y, f.Transition L R T v n (f.pos (P 0).i) y (P 0).tag.flip

theorem Channel.entry (g : f.Channel L R T v n h P)
    (ok : f.Local L R T (f.pos (P 0).i) (n+20*M)) (scale : Scale R T M)
    (space : n+7*M+6 ≤ R/4) : f.Entry L R T v n P := by
  obtain ⟨B,e,t,d⟩ := (P 0).other (by omega) (ok _ ((P 0).center (by omega)) (box_refl _ _))
  rw [← e] at ok
  obtain ⟨C,_,_,_,cut⟩ := B.next_section scale (g.axis.parallel (.inr d)) ok space
  rw [e,t] at cut
  exact ⟨_,cut⟩

namespace Channel
variable (g : f.Channel L R T v n h P)
include g

theorem read (lt : s < h) :
    (P s).tag ≠ (P (s+1)).tag.flip ∧
    f.ReadFrom L v n (f.pos (P s).i) (P s).tag (f.pos (P (s+1)).i) (P (s+1)).tag.flip ∧
    f.ReadFrom L v n (f.pos (P (s+1)).i) (P (s+1)).tag.flip (f.pos (P s).i) (P s).tag := by
  obtain ⟨_,e,_,cut⟩ := g.step s lt
  rw [e]
  exact ⟨fun h => Tag.target_ne L.guard.size _ (congrArg Tag.label h),cut.read⟩

end Channel
end FccHP.Fold
