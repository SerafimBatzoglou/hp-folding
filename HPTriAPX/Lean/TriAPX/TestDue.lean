module
public import TriAPX.TestCells

/-! Substitute the actual hundredth-unit column offsets into the
three time obligations of the clause decoder. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Lane.Schedule
variable {P : Dimensions} {I : P.anchors.Insert} {C : P.D.Catalog}
    {r : Lane P} {U : I.Disks C} {n : ℕ} {x : Fin n → C.Id} {disk : Fin P.N → C.Id}
    (h : r.Schedule U x) (F : U.FloorData P.n P.M P.m P.T P.q) (G : P.Supply U disk)
    {i : Fin n} {l c d : Fin P.N} (left : l < c) (right : c < d)

theorem test {δ : ℤ} (range : -500 ≤ δ ∧ δ ≤ 500)
    (t : r.AtCell U x i (cellIndex c δ)) :
    (h.station F G i left right).Due (1000*δ*P.M) :=
  h.scheduled F G left right t (by
    simpa only [mul_zero,sub_zero] using testRange c range (p := 0) ⟨le_rfl,by decide⟩)
    (testValue c δ)

theorem literal (a : Fin 3) (sign : Bool)
    (t : r.AtCell U x i (cellIndex c (literalOffset a sign))) :
    (h.station F G i left right).Due (literalTime P.M (200000*(a.val : ℤ)*P.M) sign) := by
  rw [←literalValue]
  exact h.test F G left right (literalRange a sign) t

theorem advance (a : Fin 2) (j : Fin 23)
    (t : r.AtCell U x i (cellIndex c (advanceOffset a j))) :
    (h.station F G i left right).Due (200000*(a.val : ℤ)*P.M + advanceTime P.M j.val) := by
  rw [←advanceValue (by have := P.room; omega)]
  exact h.test F G left right (advanceRange a j) t

theorem brief (t : r.AtCell U x i (cellIndex c (-1))) :
    (h.station F G i left right).Due (-1000*P.M) := by
  rw [show (-1000 : ℤ) = 1000*(-1) by decide]
  exact h.test F G left right (by decide) t

def check {S : Stripe F.plan} (T : Station S) (same : T.A = G.unit F c)
    (small : r.budget = 0) (t : r.AtCell U x i (cellIndex c (-1))) :
    ShortCheck T where
  row := h.stripe F
  test := h.station F G i left right
  same := same
  short := h.short F small
  due := h.brief F G left right t

end TriAPX.Patch.Dimensions.Lane.Schedule
