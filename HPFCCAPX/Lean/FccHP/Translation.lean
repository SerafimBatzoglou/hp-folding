module

public import FccHP.StripEnds

/-! A strictly increasing correspondence that covers the two integer
windows and relates their origins is the identity there. The preimage
of a covered tip is permitted to start outside the requested window. -/
@[expose] public section
namespace FccHP.Fold.Post
open Panel
variable {w : Word} {f : Fold w} {q k M R T n : ℕ} {L : Alphabet q k M}
  {A B : f.Post L R T} {i j r s : ℤ}

theorem Transfer.reflect (h : A.Transfer i j) (g : A.Transfer r s)
    (space : 4*M+6 ≤ R/4) (lt : j < s) : i < r := by
  rcases lt_trichotomy i r with l|e|l
  · exact l
  · subst r; exact (lt.ne (h.functional g space)).elim
  · exact (not_lt_of_ge lt.le (g.order h space l)).elim

theorem Transfer.extend (h : A.Transfer i i) (space : 4*M+6 ≤ R/4)
    (near : j = i+1 ∨ j = i-1) (start : ∃ r, A.Transfer j r) (end' : ∃ s, A.Transfer s j) :
    A.Transfer j j := by
  obtain ⟨r,g⟩ := start
  obtain ⟨s,t⟩ := end'
  have order := h.order g space
  have order' := g.order h space
  have rev := h.reflect t space
  have rev' := t.reflect h space
  have inside := t.reflect g space
  have inside' := g.reflect t space
  have eq : r = j := by omega
  rwa [eq] at g

theorem translation (A : f.Post L R T) (ok : f.Local L R T (f.pos A.i) (n+5*M))
    (space : n+7*M+6 ≤ R/4) (small : Small n i) : A.Transfer i i := by
  have origin : A.Transfer 0 0 :=
    ⟨by unfold Margin; omega,A,⟨rfl,by rw [onRow,zero_zsmul,add_zero]⟩,
      by rw [onRow,zero_zsmul,add_zero]⟩
  have walk (r : ℕ) (t : ℤ) (size : Small r t) (bound : Small n t) : A.Transfer t t := by
    induction r generalizing t with
    | zero =>
      rw [show t = 0 by unfold Small at size; omega]; exact origin
    | succ r ih =>
      have step (s : ℤ) (hs : Small r s) (b : Small n s) (next : t = s+1 ∨ t = s-1) :=
        (ih s hs b).extend (by omega) next
          (A.from_middle (ok.shrink (by omega)) (by omega) bound) (A.from_tip ok space bound)
      unfold Small at size bound
      rcases lt_trichotomy t 0 with l|e|g
      · exact step (t+1) (by unfold Small; omega) (by unfold Small; omega) (by omega)
      · rw [e]; exact origin
      · exact step (t-1) (by unfold Small; omega) (by unfold Small; omega) (by omega)
  exact walk _ _ small small

theorem aligned (A : f.Post L R T) (ok : f.Local L R T (f.pos A.i) (n+5*M))
    (space : n+7*M+6 ≤ R/4) (small : Small n i) (h : A.AlongRow B i) :
    B.tag = A.tag ∧ f.pos B.b.start = onRow (f.pos A.b.start) A.dock.v i := by
  obtain ⟨pad,_,g,tip⟩ := A.translation ok space small
  have eq := (h.unique g (by omega) pad).2.1
  exact ⟨axial (by omega) h.1 pad h.2,by rw [eq,tip]⟩

theorem aligned_iff (A : f.Post L R T) (ok : f.Local L R T (f.pos A.i) (n+5*M))
    (space : n+7*M+6 ≤ R/4) (small : Small n i) (B : f.Post L R T) :
    A.AlongRow B i ↔ f.pos B.b.start = onRow (f.pos A.b.start) A.dock.v i := by
  refine ⟨fun h => (aligned A ok space small h).2,?_⟩
  intro tip
  obtain ⟨_,C,g,e⟩ := A.translation ok space small
  have same := f.unique (tip.trans e.symm)
  have bEq := B.b.unique B.b.start_mem (by rw [same]; exact C.b.start_mem)
  have attach := B.leg.attached
  rw [bEq] at attach
  have mid := bonded_unique (B.center (by omega)) (C.center (by omega))
    attach C.leg.attached C.b.stop
  have sole : f.Sole B.dock.d (f.pos B.b.start) := (B.dock.gate (by omega)).sole
  rw [same] at sole
  have norm : B.dock.d = C.dock.d := sole.unique (C.dock.gate (by omega)).sole
  exact ⟨norm.trans g.1,by rw [mid]; exact g.2⟩

end FccHP.Fold.Post
