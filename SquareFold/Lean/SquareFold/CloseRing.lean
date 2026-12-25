module

public import SquareFold.CloseRows

/-! Rotate to put a fully separated row of centers at the outside,
with only the strictly interior centers required on the other row. -/
@[expose] public section
namespace SquareFold.Swing.Near
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {A B C D : Finset ℤ} {top : ℕ}

def Low (b : Board w) (top : ℕ) : Prop :=
  ¬ ChainSize b (top+1)

theorem Low.bound {k : ℕ} (z : Low b top) (h : ChainSize b k) : k ≤ top := by
  by_contra! bad
  exact z (h.shorter bad)

theorem witness (b : Board w) (top : ℕ) :
    ∃ f : Fold w, (paid f b.sites:ℤ) < 2*top+1 → Low b top := by
  by_cases ok : Low b top
  · exact ⟨line w,fun _ => ok⟩
  unfold Low at ok
  obtain ⟨f,h⟩ := (not_not.mp ok).paid_bound
  exact ⟨f,fun _ => by omega⟩

theorem Low.ring (z : Low b top)
    (a : Row b true A) (q : Row b false B) (c : Row b true C) (d : Row b false D)
    (ab : Ahead 4 A B) (bc : Ahead 2 B C)
    (cd : Ahead 2 C D) (da : Ahead 4 D (shift b.n A))
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (hd : D.Nonempty) :
    min A.card D.card + min B.card C.card ≤ top ∧
    min A.card B.card + min D.card C.card ≤ top := by
  have h := z.bound <| draw a q c d ab bc cd da ha hb hc hd
  have k := z.bound <| draw q c d a.up bc cd da (ab.up _) hb hc hd (ha.image _)
  rw [shift_card] at k
  omega

theorem Low.rotate (z : Low b top)
    (a : Row b true A) (q : Row b false B) (c : Row b true C) (d : Row b false D)
    (ab : Ahead 2 A B) (bc : Ahead 4 B C)
    (cd : Ahead 4 C D) (da : Ahead 2 D (shift b.n A))
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (hd : D.Nonempty) :
    min A.card D.card + min B.card C.card ≤ top ∧
    min A.card B.card + min D.card C.card ≤ top := by
  have := z.ring c d a.up q.up cd da (ab.up _) (bc.up _) hc hd (ha.image _) (hb.image _)
  rw [shift_card,shift_card] at this
  omega

end SquareFold.Swing.Near
