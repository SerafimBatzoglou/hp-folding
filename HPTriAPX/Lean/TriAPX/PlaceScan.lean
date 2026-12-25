module
public import TriAPX.DiskSites

/-! Execute a predicate at the requested disk, without computing any
of the inverse permutations via a choice function. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

theorem LaneTime.reversed {U R : Type} {k : U → R} {x : U → Tape}
    {P : U → Dimensions} {L : ∀ u, (P u).Lane} (h : LaneTime k x L) :
    Fast k x (fun u => [!(L u).forward]) :=
  Selects.bit h.direction (fun _ b => [!b]) (fun _ => .const _ _ _)

namespace Drawing
variable {U V R : Type} {k : U → R} {x : U → Tape} {A : U → Single}
  (h : Drawing k x A)
include h

theorem query (d : ∀ u, (A u).C.Id) (idx : Count k x (fun u => (d u).2.val))
    (p : U → ℤ → Bool → Prop)
    (run : ∀ (W : Type) (f : W → U) (z : W → Tape) (a : W → ℤ) (b : W → Bool),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Signed (fun w => k (f w)) z a →
      Fast (fun w => k (f w)) z (fun w => [b w]) →
      Check (fun w => k (f w)) z (fun w => p (f w) (a w) (b w))) :
    Check k x (fun u => p u ((A u).first (d u)) ((A u).facing (d u))) := by
  apply Check.iff _ (fun u => recordAt (A u) (d u) (p u))
  unfold recordsAt
  apply Check.or
  · apply Check.some (fun u => Numbering.fin (A u).P.N) _ h.inventory.sizes.columns
    intro W f z i src a
    have s := (h.pull src).inventory
    exact (Check.eq (s.gateIndex (j := i) a) (Pins.count_from idx src)).and
      (run W f z _ (fun _ => false) src (s.rail.enter a) (.const _ _ _))
  apply Check.some (fun u => Numbering.fin (A u).n) _ h.data.len
  intro W f z i src a
  have s := h.pull src
  have t := Pins.count_from idx src
  apply Check.or
  · apply Check.fixed
    intro j
    have b := s.main i a
    have c := b.atSlot W id z (fun _ => j) (.refl _ _) (.const _ _ j.val)
    exact (Check.eq c t).and (run W f z _ _ src (s.mainStart i a j) b.lane.reversed)
  apply Check.fixed
  intro j
  have b := s.brief i a j
  have c := b.atSlot W id z (fun _ => (0 : Fin 1)) (.refl _ _) (.const _ _ 0)
  exact (Check.eq c t).and (run W f z _ _ src (s.briefStart i a j) b.lane.reversed)

end Drawing
end TriAPX.Program
