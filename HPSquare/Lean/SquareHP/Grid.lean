module

public import SquareHP.Enumerate
public import SquareHP.Intervals

/-! Specialize the rank accounting to actual folds. Every spacer between
    the two guards belongs to one interval on its row. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
  (low : 672*(s.ceiling-f.score) < s.mobile) {l : ℕ} (h : Block l)

noncomputable def numbered : B.Numbering (B.centers f l) (B.pickTrack f l) l (l+4) :=
  Classical.choice ((B.local_aligned f l).numbering (by omega) (B.local_nonempty f low h))

noncomputable def grid : Grid (s.width l) (B.centers f l).card := fun r => {
  atCol := fun k => B.loc (B.pickTrack f l ((B.numbered f low h).atCol k) (l+r.val))
  bound := by
    intro k _
    have a := (B.local_aligned f l).rank_lt ((B.numbered f low h).valid k)
      (show l ≤ l+r.val by omega) (by omega)
    rwa [h.width s _ (by omega) (by omega)] at a
  strict := (B.numbered f low h).mono _ (by omega) (by omega)
}

theorem grid_cost : (B.grid f low h).charge (Finset.range ((B.centers f l).card-1)) ≤
    20*(B.loss f (l+1) + B.loss f (l+3)) := by
  have := (B.grid f low h).total
  have := B.centers_size f low h
  omega

theorem grid_find (r : Fin 5) {a : ℕ}
    (left : s.guards/2 ≤ a) (right : a < s.width l - s.guards/2) :
    let R := B.grid f low h r
    R.Holds (R.holder a) a := by
  let R := B.grid f low h r
  have pos := Finset.card_pos.mpr (B.local_nonempty f low h)
  have m := R.margins pos
  have d := B.local_loss f h
  have z := B.centers_size f low h
  change R.Holds (R.holder a) a
  apply R.find <;> unfold guards anchor at left right <;> omega

theorem grid_unique (r : Fin 5) {a i j : ℕ}
    (u : (B.grid f low h r).Holds i a) (v : (B.grid f low h r).Holds j a) : i = j :=
  le_antisymm (u.ordered v le_rfl) (v.ordered u le_rfl)

end SquareHP.Rails.Size.Program
