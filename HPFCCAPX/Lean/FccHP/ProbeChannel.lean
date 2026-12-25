module

public import FccHP.ProbeRow

/-! Move from one side of the cut to the other in either direction.
The channel may be expressed in any choice of chart. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {x y X Y v d p z : Site} {a b : Tag q} {i j t : ℤ}
  {A B C D E I J : Idx w} {l r m : ℕ}
  {U V W : ℕ → Idx w} {P : ℕ → f.Post L R T} {s : ℕ}

namespace Channel
variable (g : f.Channel L R T v n h P)
include g

theorem probe (lt : s < h) (sign : t = 1 ∨ t = -1)
    (lo : f.Seat v P s n I i) (start : f.Seat v P (s+1) n A j)
    (near : f.Seat v P (s+1) n B (j+t)) (far : f.Seat v P (s+1) n C (j+2*t))
    (pad : Small n (i+2*t))
    (link : L.Connects I (P s).tag A (P (s+1)).tag.flip)
    (turn : L.Connects B (P (s+1)).tag.flip C (P (s+1)).tag.flip) :
    ∃ D E, f.Seat v P s n D (i+t) ∧ f.Seat v P s n E (i+2*t) ∧
      f.TurnProbe L (P (s+1)).tag.flip A B C D E := by
  obtain ⟨_,e,_,_,_,_,_,_,low,high,cut,_⟩ := g.step s lt
  rw [e] at link turn ⊢
  obtain ⟨_,_,u,z,probe⟩ := cut.probe low high sign lo.bound start.bound pad far.bound
    lo.site start.site near.site far.site link.symm turn
  have := lo.bound
  unfold Small at pad this
  exact ⟨_,_,⟨by unfold Small; omega,u⟩,⟨pad,z⟩,probe⟩

theorem reverse_probe (lt : s < h) (sign : t = 1 ∨ t = -1)
    (lo : f.Seat v P s n I i) (start : f.Seat v P (s+1) n A j)
    (near : f.Seat v P (s+1) n B (j+t)) (far : f.Seat v P (s+1) n C (j+2*t))
    (one : f.Seat v P s n D (i+t)) (two : f.Seat v P s n E (i+2*t))
    (three : f.Seat v P s n J (i+3*t))
    (link : L.Connects I (P s).tag A (P (s+1)).tag.flip)
    (turn : L.Connects D (P s).tag E (P s).tag)
    {K : Idx w} (next : L.Connects J (P s).tag K (P (s+1)).tag.flip)
    (mid : Center K) (space : -(n : ℤ) < i+3*t ∧ i+3*t < n) :
    f.TurnProbe L (P s).tag J E D C B := by
  have reduced : f.Seat v P s (n-1) J (i+3*t) := ⟨by unfold Small; omega,three.site⟩
  obtain ⟨k,slot⟩ := g.forward lt (by omega) reduced next mid
  have site := slot.enlarge (by omega : n-1+1 ≤ n)
  have delta := g.step_delta lt lo three start site link next
  rw [show k = j+3*t by omega] at site
  obtain ⟨_,e,_,_,_,_,_,_,low,high,cut,_⟩ := g.step s lt
  rw [e] at next
  have pos := two.site
  have pos' := one.site
  have bound := one.bound
  have other := near.bound
  rw [show i+2*t = i+3*t+ -t by omega] at pos
  rw [show i+t = i+3*t+2* -t by omega] at pos' bound
  rw [show j+t = j+3*t+2* -t by omega] at other
  obtain ⟨_,_,c,b',probe⟩ := cut.rev.probe high low (t := -t) (by omega)
    site.bound three.bound other bound site.site three.site pos pos' next turn.symm
  rw [show j+3*t+ -t = j+2*t by omega] at c
  rw [show j+3*t+2* -t = j+t by omega] at b'
  rwa [f.unique (c.trans far.site.symm),f.unique (b'.trans near.site.symm)] at probe

end Channel
end FccHP.Fold
