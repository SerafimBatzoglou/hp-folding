module

public import SquareFold.CutRules

/-! From checked ranks to a physical walk with a fixed crossing bound. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP Rung Circle

variable {N R : ℤ} {M : ℤ → Prop} {i o : Mask} {z t : Data} {k l : ℕ}

theorem built_cast (e : k = l) {p : Built N R M i o t l}
    {a : Built N R M i o t k = Built N R M i o t l}
    (b : Bounded p.seg.layer 1) : Bounded (a.mpr p).seg.layer 1 := by
  subst k
  exact b

theorem expand_bounded {S : ℤ} (q : Rule) (ok : Rule.valid i z q) (m : Marked R M t)
    (st : Extends z t) (inner : Stretch S (R-t.d-t.e))
    (room : t.d+t.e < R) (outer : R < N) :
    Bounded (expand q ok m st inner room outer).seg.layer 1 := by
  unfold expand
  apply built_cast (congrArg (· + Layer.point S) (st.price q))
  apply built_cast (congrArg (Rule.bonus t q + ·) inner.price)
  exact build_bounded q (st.guards ok) m room outer

variable {n : ℕ} {X Y : Fin n → ℤ} {u v : Fin n} {m : Move n} {r : Mask}

theorem piece_bounded (a : Tracks X Y) (s : AtRung Y u v N R M) (t : Test X u v r m) :
    Bounded (piece a s t).seg.layer 1 := by
  unfold piece
  apply expand_bounded

theorem schedule_cast {A B : Rays} (e : k = l) (f : A = B) {p : Schedule N R M B l}
    {a : Schedule N R M A k = Schedule N R M B l}
    (b : Bounded p.compile.layer 1) : Bounded (a.mpr p).compile.layer 1 := by
  subst k A
  exact b

theorem schedule_more {A : Rays} {p : Segment N R M A k}
    {q : Schedule N p.inner p.remap p.output l}
    (a : Bounded p.layer 1) (b : Bounded q.compile.layer 1) :
    Bounded (Schedule.more p q).compile.layer 1 := a.stack b

theorem interpret_bounded (a : Tracks X Y) (s : AtRung Y u v N R M)
    (m : Move n) (ms : List (Move n)) (ok : check X u v r (m::ms) = true) :
    Bounded (interpret a s m ms ok).compile.layer 1 := by
  induction ms generalizing u v r R M m with
  | nil =>
    rw [interpret.eq_1]
    apply schedule_cast rfl rfl
    exact piece_bounded _ _ _
  | cons d ds ih =>
    rw [interpret.eq_2]
    apply schedule_cast rfl rfl
    apply schedule_more
    · exact piece_bounded _ _ _
    apply schedule_cast rfl (Built.output _)
    apply ih
    all_goals rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok; exact ok

theorem draw_plan {w : Word} {s : Finset (Idx w)} (p : Plan s.card)
    (ok : p.accepts (lower (gap s)) = true) :
    Thin (p.draw ok).pos 12 := by
  unfold Plan.draw Segment.result
  apply Bounded.toFold (K := 1)
  exact interpret_bounded _ _ _ _ _

end SquareFold.Sweep
