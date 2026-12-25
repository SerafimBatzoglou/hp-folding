module
public import TriAPX.ScanQuery

/-! Traverse a contact-pair circuit, including the case in which
its second arc goes backwards on the backbone. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

structure RimTime {U R : Type} (k : U → R) (x : U → Tape)
    (C : U → TriAPX.Circuit) : Prop where
  len : Count k x (fun u => (C u).len)
  get : ∀ (W : Type) (g : W → U) (z : W → Tape) (i : W → ℕ),
    Fast (fun t => k (g t)) z (fun t => x (g t)) →
    Count (fun t => k (g t)) z i →
    Location (fun t => k (g t)) z (fun t => (C (g t)).p (i t))

structure Spliced {U R : Type} (k : U → R) (x : U → Tape) {w : U → Word}
    {f : ∀ u, Fold (w u)} (b : ∀ u, ContactPair (f u)) : Prop where
  a : Ends k x (fun u => (b u).a)
  b : Ends k x (fun u => (b u).b)

namespace Spliced
variable {U V R : Type} {k : U → R} {x : U → Tape} {w : U → Word} {f : ∀ u, Fold (w u)} {b : ∀ u, ContactPair (f u)}
  (h : Spliced k x b)
include h

theorem pull {g : V → U} {z : V → Tape}
    (src : Fast (fun v => k (g v)) z (fun v => x (g v))) :
    Spliced (fun v => k (g v)) z (fun v => b (g v)) :=
  ⟨h.a.pull src,h.b.pull src⟩

theorem first : Count k x (fun u => (b u).first) := h.b.left.sub h.a.left

theorem len : Count k x (fun u => (b u).length) := by
  have a := h.a.right
  have c := h.b.right
  have d := (a.sub c).add (c.sub a)
  apply ((h.first.add d).add (.const _ _ 2)).congr
  intro u
  unfold ContactPair.length ContactPair.second
  omega

theorem index {i : U → ℕ} (n : Count k x i) :
    Count k x (fun u => ((b u).index (i u)).val) := by
  have d := n.sub h.first.succ
  have z := h.b.right
  have t := (Check.le z h.a.right).select (z.add d) (z.sub d)
  apply ((Check.le n h.first).select (h.a.left.add n)
    ((Check.lt n h.len).select t h.a.left)).congr
  intro u
  unfold ContactPair.index
  split_ifs <;> rfl

theorem rim (p : Positions k x (fun u => (f u).pos)) :
    RimTime k x (fun u => (b u).circuit) :=
  ⟨h.len,fun _ _ _ _ src n => (p.pull src).get _ ((h.pull src).index n)⟩

end Spliced
end TriAPX.Program
