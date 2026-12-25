module
public import TriAPX.LevelPart

/-! Recover a turn or supply role from the global wall index.
Several anchors may identify the same final turn. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
open Formula
variable {v n : ℕ} {P : Dimensions} {F : Formula v n}

theorem Lane.readTurn (r : Lane P) (f : Bool) : P.turn f (r.ix f) = r.turnAt f := by
  obtain ⟨a,b⟩ := r.sides f
  have t := P.index (t := r.turnAt f) (j := 0) (by omega) (by
    have := P.counts; unfold copies; split <;> omega)
  rw [a,Nat.add_zero] at t
  exact t.2.2.1

namespace Part
variable (B : P.Part F) {w : Word} {p : ℕ} {L : Level w p}

def roster (L : Level w p) (slot : Fin L.n ≃ F.DiskId) : Roster F L where
  slot := slot
  rows := rowsAt n B.block
  right i := if i < P.N then (B.role i).map Sum.inr else some (.inl (P.turn true i))
  left i := some (P.turn false i)

variable (slot : Fin L.n ≃ F.DiskId)

theorem supplyRole (x : F.ColumnId) :
    (B.roster L slot).right (B.pos x) = some (.inr x) := by
  simp only [roster,(B.pos x).isLt,ite_true,B.reads,Option.map_some]

theorem turns (a : RowId n) :
    let R := B.roster L slot
    let r := B.row a
    (R.right (r.ix true) = some (.inl (R.rows.number a)) ∧
      R.left (r.ix false) = some (R.rows.number a+1)) ∨
    (R.right (r.ix true) = some (.inl (R.rows.number a+1)) ∧
      R.left (r.ix false) = some (R.rows.number a)) := by
  have lo : P.N ≤ (B.row a).ix true := ((B.row a).range true).1
  simp only [roster,ite_eq_right (not_lt.mpr lo),Lane.readTurn,Lane.turnAt]
  have t : (B.row a).i = (rowsAt n B.block).number a + 1 := rfl
  cases e : (B.row a).forward <;> simp [t]

theorem rowAt {Y : Plan w} {S : Stripe Y} (a : RowId n)
    (r : S.ix = (B.row a).ix true) (l : S.iy = (B.row a).ix false)
    (test : ∀ j, ∃ u, S.item j = (B.roster L slot).fetch (.inr (a.1,u))) :
    (B.roster L slot).RowAt S a :=
  ⟨by rw [r,l]; exact B.turns slot a,test⟩

end Part
end TriAPX.Patch.Dimensions
