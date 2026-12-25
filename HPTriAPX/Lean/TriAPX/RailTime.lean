module
public import TriAPX.GroupTime

/-! Reduce the rail clock to the lengths of the gates and the rows.
The two prefix sums include only the charges before the given visit. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Patch Slots

structure RailTime {U R : Type} (k : U → R) (x : U → Tape) {P : U → Dimensions}
    (B : ∀ u, (P u).Rail) : Prop where
  sizes : Sizes k x P
  gate : ∀ (W : Type) (f : W → U) (z : W → Tape) (i : W → ℕ),
    Fast (fun w => k (f w)) z (fun w => x (f w)) →
    Count (fun w => k (f w)) z i →
    Signed (fun w => k (f w)) z (fun w => (B (f w)).gateLen (i w))
  row : ∀ (W : Type) (f : W → U) (z : W → Tape) (i : W → ℕ),
    Fast (fun w => k (f w)) z (fun w => x (f w)) →
    Count (fun w => k (f w)) z i →
    Signed (fun w => k (f w)) z (fun w => (B (f w)).rowLen (i w))

namespace RailTime
variable {U V R : Type} {k : U → R} {x : U → Tape} {P : U → Dimensions}
  {B : ∀ u, (P u).Rail} {i : U → ℕ} (h : RailTime k x B)
include h

theorem pull {f : V → U} {z : V → Tape}
    (src : Fast (fun w => k (f w)) z (fun w => x (f w))) :
    RailTime (fun w => k (f w)) z (fun w => B (f w)) :=
  ⟨h.sizes.pull src,fun W g y i t => h.gate W (f ∘ g) y i (t.trans (src.pull g)),
    fun W g y i t => h.row W (f ∘ g) y i (t.trans (src.pull g))⟩

theorem detour : Signed k x (fun u => 2*((P u).T-1)) :=
  (Signed.const _ _ 2).mul (h.sizes.pitch.sub (.const _ _ 1))

theorem extra (a : Count k x i) : Signed k x (fun u => (B u).extra (i u)) :=
  ((h.detour.add (h.sizes.stripWidth true a)).add (h.gate U id x i (.refl _ _) a)).sub
    ((Signed.const _ _ 2).mul h.sizes.port)

theorem delay (a : Count k x i) : Signed k x (fun u => (B u).delay (i u)) :=
  Signed.prefix a (fun u => (B u).extra)
    (fun _ _ _ _ src idx => (h.pull src).extra idx)

theorem supplyTime (a : Count k x i) : Signed k x (fun u => (B u).supplyTime (i u)) :=
  (((h.sizes.socketSupply a).sub (Rows.horizontal 0 h.sizes.guard)).add h.detour).add (h.delay a)

theorem enter (a : Count k x i) : Signed k x (fun u => (B u).enter (i u)) :=
  (((h.supplyTime a).add ((Signed.const _ _ 2).mul
    (h.sizes.stripWidth true a))).add h.sizes.pitch).add (.const _ _ 19)

theorem base : Signed k x (fun u => (B u).base) :=
  (((h.sizes.supply.add ((Signed.const _ _ 30).mul h.sizes.large)).sub
    (Rows.horizontal 0 h.sizes.guard)).add h.detour).add (h.delay h.sizes.columns)

theorem inc (a : Count k x i) : Signed k x (fun u => (B u).inc (i u)) :=
  (((Signed.const _ _ 2).mul (h.sizes.tw a)).add
    (.const _ _ 20)).add (h.row U id x i (.refl _ _) a)

theorem turn (a : Count k x i) : Signed k x (fun u => (B u).u (i u)) :=
  h.base.add (Signed.prefix a (fun u => (B u).inc)
    (fun _ _ _ _ src idx => (h.pull src).inc idx))

theorem rowBase (a : Count k x i) : Signed k x (fun u => (B u).rowBase (i u)) :=
  ((h.turn a).add ((Signed.const _ _ 2).mul (h.sizes.tw a))).add (.const _ _ 10)

theorem group (f : Bool) : Signed k x (fun u => (B u).group f) := by
  have test : Check k x (fun _ => f = true) := ⟨fun _ => f,Fast.const _ _ _,fun _ => Iff.rfl⟩
  exact (h.turn h.sizes.lanes).add (test.branch h.sizes.cross (.const _ _ 0))

theorem finish : Signed k x (fun u => (B u).finish) :=
  ((h.group true).add (h.sizes.duration true)).add
    ((h.sizes.west.sub (h.sizes.outward h.sizes.lanes.succ)).sub (h.sizes.groupSpan true))

theorem tick (f : Bool) (a : Count k x i) : Signed k x (fun u => (B u).tick f (i u)) :=
  (Check.lt a (h.sizes.initialCount f)).branch (h.supplyTime a)
    ((Check.lt a (h.sizes.stem f)).branch (h.turn (h.sizes.turnAt f a))
      ((h.group f).add (h.sizes.groupArrival f a)))

end RailTime
end TriAPX.Program
