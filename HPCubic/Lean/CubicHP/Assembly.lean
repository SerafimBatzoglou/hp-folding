module

public import CubicHP.PieceLedger

/-! From decisions on the two readings to the final ratio.
The cut, height, target counts and credit chain are derived here. -/
@[expose] public section
namespace CubicHP.Ratio
noncomputable section

namespace Mixed
open Circle Suffix

structure Plans where
  forward : Policy
  backward : Policy

namespace Plans

variable (a : Plans) (w : Word)

def s := Policy.count a.forward (primary w)
def t := Policy.count a.backward (opposite w)
def cut := Meeting.choose (a.s w) (a.t w) (size w)
def other := size w - a.cut w
def first := Policy.book a.forward (primary w) (a.cut w)
def second := Policy.book a.backward (opposite w) (a.other w)
def price := sum Piece.price (a.first w) + sum Piece.price (a.second w)
def payment := sum Piece.payment (a.first w) + sum Piece.payment (a.second w)

def Valid :=
  Policy.Valid a.forward (primary w) (size w) ∧ Policy.Valid a.backward (opposite w) (size w)

theorem left_scan : Scan (primary w) (size w) (a.s w) := scan (Suffix.left w) _
theorem right_scan : Scan (opposite w) (size w) (a.t w) := scan (Suffix.right w) _

theorem split : a.cut w + a.other w = size w :=
  Nat.add_sub_of_le (Meeting.near (a.left_scan w) (a.right_scan w)).1

theorem discrepancy :
    a.s w (a.cut w) ≤ a.t w (a.other w) + 113 ∧
    a.t w (a.other w) ≤ a.s w (a.cut w) + 113 :=
  (Meeting.near (a.left_scan w) (a.right_scan w)).2

def Capacity :=
  Meeting.Budget (a.s w (a.cut w)) (a.t w (a.other w))
    (sum Piece.secondary (a.first w)) (sum Piece.secondary (a.second w))

theorem targets :
    sum Piece.secondary (a.first w) = a.cut w - tally (primary w) (a.cut w) ∧
    sum Piece.secondary (a.second w) = a.other w - tally (opposite w) (a.other w) := by
  have := a.split w
  exact ⟨Policy.total _ (Suffix.left w) (by omega : a.cut w ≤ size w),
    Policy.total _ (Suffix.right w) (by omega : a.other w ≤ size w)⟩

theorem capacity (k : cutoff ≤ minority w) : a.Capacity w := by
  unfold Capacity
  rw [(a.targets w).1,(a.targets w).2]
  exact Meeting.budget (a.left_scan w) (a.right_scan w) ((by decide : 11000 ≤ cutoff).trans k)

theorem drawn {m : ℕ} (v : a.Valid w)
    (draw : 3*(minority w + height w (a.cut w)) + a.payment w ≤ 2*(m+2424)) :
    Drawn (minority w) m (height w (a.cut w)) (a.first w) (a.second w) := by
  have e := a.split w
  refine ⟨?_,Policy.accounted v.1 (Suffix.left w) (by omega : a.cut w ≤ size w),
    Policy.accounted v.2 (Suffix.right w) (by omega : a.other w ≤ size w),draw⟩
  rw [(a.targets w).1,(a.targets w).2]
  exact (Circle.cut e).2.1

end Plans

/-- The local algorithms need only compile the decision at a given
endpoint and incoming state. The scan compiler then supplies both cuts. -/
structure LocalTime (a : Word → Plans) : Prop where
  left : Cost.Offer letters (fun w => Policy.menu (a w).forward)
  right : Cost.Offer letters (fun w => Policy.menu (a w).backward)

structure ScanTime (a : Word → Plans) : Prop where
  left : Cost.Access letters (fun w => (a w).s w)
  right : Cost.Access letters (fun w => (a w).t w)
  cut : Cost.Num letters (fun w => (a w).cut w)
  other : Cost.Num letters (fun w => (a w).other w)

theorem compile {a : Word → Plans} (h : LocalTime a) : ScanTime a := by
  have inp : Cost.Input letters id := Cost.Writes.input _
  have l : Cost.Access letters (fun w => (a w).s w) :=
    Cost.Offer.markers (x := letters) (o := fun w => Policy.menu (a w).forward) (p := primary) h.left inp.primary
  have r : Cost.Access letters (fun w => (a w).t w) :=
    Cost.Offer.markers (x := letters) (o := fun w => Policy.menu (a w).backward) (p := opposite) h.right inp.opposite
  have c : Cost.Num letters (fun w => (a w).cut w) := Cost.Num.meeting (x := letters) (n := size)
    (s := fun w => (a w).s w) (t := fun w => (a w).t w)
    inp.retained l r
  exact ⟨l,r,c,CubicHP.Machine.Stack.Count.sub (n := size) (m := fun w => (a w).cut w) inp.retained c⟩

end Mixed

/-- Physical and circular obligations. The clipping capacity bounds
and timing of the scans are supplied to the builders. -/
def Physical (a : Word → Mixed.Plans) : Prop :=
    Mixed.ScanTime a → (∀ w, cutoff ≤ minority w → (a w).Capacity w) →
      ∃ m c : Solver, Cost.Program m ∧ Cost.Program c ∧
        ∀ w, cutoff ≤ minority w →
          3*(minority w + Circle.height w ((a w).cut w)) + (a w).payment w ≤
            2*((m w).score+2424) ∧
          ∃ b, Bands.Circular (minority w) (c w).score ((a w).price w) b

def Constructions : Prop :=
  ∃ a : Word → Mixed.Plans, Mixed.LocalTime a ∧
    (∀ w, cutoff ≤ minority w → (a w).Valid w) ∧ Physical a

theorem constructions_suffice (h : Constructions) : Target := by
  obtain ⟨a,time,localProof,build⟩ := h
  obtain ⟨m,c,hm,hc,score⟩ := build (Mixed.compile time) (fun w => (a w).capacity w)
  apply layouts_suffice
  refine ⟨m,c,hm,hc,?_⟩
  intro w k
  obtain ⟨walk,b,rows⟩ := score w k
  exact ⟨_,_,_,b,(a w).drawn w (localProof w k) walk,rows⟩

end
end CubicHP.Ratio
