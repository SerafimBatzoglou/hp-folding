module

public import FccHP.PacketOrder

/-! One actual through pins the pair on the other side of an
adjacent turn. This includes both alignments and either sign. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T : ℕ} {L : Alphabet q k M}
  {x y X Y v d p z : Site} {a : Tag q} {i j t : ℤ}

theorem Cut.anchored (c : f.Cut L R T X Y d v p z (-(n : ℤ)) n)
    (sign : t = 1 ∨ t = -1) (hi : Small n i) (hj : Small n j)
    (hi₂ : Small n (i+2*t)) (hj₂ : Small n (j+2*t))
    (anchor : f.Through X Y v i j) (turn : f.Through Y Y v (j+t) (j+2*t)) :
    f.Through X X v (i+t) (i+2*t) := by
  unfold Small at hi hj hi₂ hj₂
  have hi₁ : Small n (i+t) := by unfold Small; omega
  have hj₁ : Small n (j+t) := by unfold Small; omega
  rcases c.step hi₁.1 hi₁.2 with same|⟨r,cross⟩
  · have bad : ¬ f.Through X X v (i+t) i := by
      intro g
      exact c.disjoint hi₁.1 hi₁.2 hj.1 hj.2 (PPBond.unique g.rev anchor)
    rcases same.index with e|e
    · unfold TurnAt at e
      rcases sign with eq|eq
      · rwa [show i+t+1 = i+2*t by omega] at e
      · rw [show i+t+1 = i by omega] at e; exact (bad e).elim
    · unfold TurnAt at e
      rw [sub_add_cancel] at e
      rcases sign with eq|eq
      · rw [show i+t-1 = i by omega] at e; exact (bad (PPBond.symm e)).elim
      · rw [show i+t-1 = i+2*t by omega] at e; exact PPBond.symm e
  · have first := c.project hi.1 hi.2 hj.1 hj.2 anchor
    have slot : r = j+t ∨ r = j+2*t := by
      have := first.2
      have := cross.2
      rcases sign with e|e
      · have := first.order c.frame.axis cross (by omega)
        omega
      · have := cross.order c.frame.axis first (by omega)
        omega
    rcases slot with eq|eq
    · subst r
      exact (c.disjoint hi₁.1 hi₁.2 hj₂.1 hj₂.2 (PPBond.unique cross.1.rev turn)).elim
    · subst r
      exact (c.disjoint hi₁.1 hi₁.2 hj₁.1 hj₁.2 (PPBond.unique cross.1.rev turn.rev)).elim

end FccHP.Fold
