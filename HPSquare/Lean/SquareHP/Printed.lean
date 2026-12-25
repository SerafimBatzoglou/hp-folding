module

public import SquareHP.Catalog

/-! All internal movement sums and all retained clusters are taken
    on the very same interval that will be read as a piece. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
open Strip

variable {ι : Type} (P : Plan) (I : Finset ι) (start len : ι → ℕ)

structure Printed : Prop extends Catalog I start len P.size.groups where
  movement : ∀ i ∈ I, ∀ j, j+1 < len i → P.internal (start i+j)

variable (f : Fold P.word) (low : 672*(P.size.ceiling-f.score) < P.size.mobile)

noncomputable def missing := Strip.lost I start len (P.rejects f low)

namespace Printed
variable {P I start len f low} {i : ι} (C : P.Printed I start len)
  (a : i ∈ I) (b : i ∉ P.missing I start len f low)

include C in
theorem cost (S : P.Scaled) (T : P.FrameBound) (R : P.LargeRadii) :
    (P.missing I start len f low).card*3 ≤ 400*(P.size.ceiling-f.score)+3*66690 :=
  (Nat.mul_le_mul_right 3 (C.toCatalog.cost (P.rejects f low))).trans
    (P.reject_count f low S T R)

include C a b

theorem cluster {j : ℕ} (h : j < len i) :
    P.Cluster f low mobileBlock (start i+j) ∧ P.safe f (start i+j) :=
  P.retained f low (C.toCatalog.valid a h) (survives a b h)

theorem straight (S : P.Scaled) : P.StraightPiece f (start i) (start i+len i-1) := by
  have := C.length i a
  have legs (k) (u : start i ≤ k) (v : k < start i+len i-1) : P.Leg f low mobileBlock k := by
    let j := k-start i
    have h : j+1 < len i := by unfold j; omega
    have m := C.movement i a j h
    have c := (C.cluster a b (j := j) (by omega)).1
    have e := (C.cluster a b h).1
    rw [show start i+(j+1) = k+1 by unfold j; omega] at e
    rw [show start i+j = k by unfold j; omega] at c m
    exact ⟨c,e,m⟩
  obtain ⟨v,d,t⟩ := P.piece_axis f low mobileBlock S (by omega : start i ≤ start i+len i-1) legs
  refine ⟨v,d,t,fun j k u le w => accumulating S le ?_⟩
  exact fun z g h => ⟨t z (by omega) (by omega),(legs z (by omega) (by omega)).move⟩

theorem measured (S : P.Scaled) :
    P.vector f (start i) ∈ dirs ∧ ∀ j, j < len i →
      supDist (P.center f (start i+j)) (P.straighten f (start i) (start i+j)) ≤
        30*P.wallMargin := by
  have := C.length i a
  have := C.range i a
  have m := C.movement i a 0 (by omega)
  rw [Nat.add_zero] at m
  obtain ⟨v,e⟩ := P.read_piece f S (by omega) (by omega) m (C.straight a b S)
  refine ⟨(P.reader f).direction_unit v,fun j h => P.within f S (by omega) ?_⟩
  exact e _ _ le_rfl (by omega) (by omega)

end Printed
end SquareHP.Rails.Size.Plan
