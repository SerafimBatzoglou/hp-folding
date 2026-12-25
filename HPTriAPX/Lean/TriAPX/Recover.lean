module
public import TriAPX.PickLink

/-! Deterministic guard-link recovery. An excessive deficit returns
none. Otherwise the output determines the registered coordinates of
every letter, without constructing a filled disk or searching for stops. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {k s : ℕ} {f : Fold w}

namespace Frame
variable (U : Frame w k) (cap : Isolated w) (odd : OddBlocks w)
  (tail : Tailed w s) (small : 22 * deficit f < k)

def pick : ContactPair f :=
  let u := U.A.picked cap odd tail small
  let v := U.B.picked cap odd tail small
  let ord := U.A.order_pages U.B cap odd tail small U.order u v
  ⟨U.A.pick cap odd tail small,U.B.pick cap odd tail small,
    (f.scanned u.scan).1,(f.scanned v.scan).1,ord.1,ord.2.1,ord.2.2.1⟩

theorem picked : U.Captured (U.pick cap odd tail small) := by
  have u := U.A.picked cap odd tail small
  have v := U.B.picked cap odd tail small
  exact ⟨u,v,(U.A.order_pages U.B cap odd tail small U.order u v).2.2.2⟩

end Frame

structure RoofData {w : Word} (f : Fold w) where
  pairs : Fin 3 → ContactPair f
  patch : Edge w

namespace RoofData
variable (D : RoofData f)

def pair := D.pairs 2
def cycle := D.pair.circuit
def time := D.pair.returnTime D.patch.2
def locate (E R : ℤ) (j : Idx w) := D.cycle.roofMap D.time E R (f.pos j)

end RoofData

namespace Roof
variable (U : Roof w k) (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s)

def recover (f : Fold w) : Option (RoofData f) :=
  if h : 22 * deficit f < k then
    some ⟨fun i => (U.unit i).pick cap odd tail h,U.patch.pick cap odd tail h⟩
  else none

structure Recovered (D : RoofData f) (E R : ℤ) : Prop where
  selected : ∀ i, (U.unit i).Captured (D.pairs i)
  patch : U.patch.Link f D.patch
  lower : D.pair.onReturn D.patch.2
  enclosed : (U.unit 2).payload.image f.pos ⊆ D.cycle.openSites
  map : D.cycle.Registered D.time E R

theorem none_iff (f : Fold w) : U.recover cap odd tail f = none ↔ k ≤ 22 * deficit f := by
  unfold recover
  split <;> simp_all

theorem recover_spec {E R : ℤ} (sz : U.Sized E R) {D : RoofData f}
    (got : U.recover cap odd tail f = some D) : U.Recovered D E R := by
  unfold recover at got
  split at got
  · rename_i small
    obtain rfl := Option.some.inj got
    have h := fun i => (U.unit i).picked cap odd tail small
    have link := U.patch.picked cap odd tail small
    exact ⟨h,link,U.lower_patch (h 2) link,(h 2).holds,U.registered sz tail h link⟩
  contradiction

theorem obtain_data {E R : ℤ} (sz : U.Sized E R) (small : 22 * deficit f < k) :
    ∃ D, U.recover cap odd tail f = some D ∧ U.Recovered D E R := by
  cases eq : U.recover cap odd tail f with
  | none => exact (small.not_ge ((U.none_iff cap odd tail f).mp eq)).elim
  | some D => exact ⟨D,rfl,U.recover_spec cap odd tail sz eq⟩

theorem approximate {E R : ℤ} (sz : U.Sized E R) {a b : ℕ} (ap : Approx f a b)
    (witness : Fold w) (room : 22*(b*deficit witness + a*(4*(hs w).card)) < b*k) :
    ∃ D, U.recover cap odd tail f = some D ∧ U.Recovered D E R :=
  U.obtain_data cap odd tail sz (ap.guard_budget cap witness room)

end Roof
end TriAPX
