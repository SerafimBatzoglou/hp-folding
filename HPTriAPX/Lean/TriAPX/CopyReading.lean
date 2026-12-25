module
public import TriAPX.TargetTime

/-! A query algorithm for the full assignment restricts to every copy
and writes the original variables of its seven-row packets. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Patch
variable {U V R : Type} {k : U → R} {x : U → Tape} {n m : U → ℕ}

def Reading (k : U → R) (x : U → Tape) (y : ∀ u, Assignment (n u)) :=
  ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, Fin (n (f w))),
    Fast (fun w => k (f w)) z (fun w => x (f w)) →
    Count (fun w => k (f w)) z (fun w => (j w).val) →
    Check (fun w => k (f w)) z (fun w => y (f w) (j w) = true)

theorem Reading.pull {y : ∀ u, Assignment (n u)} (h : Reading k x y)
    {f : V → U} {z : V → Tape} (src : Fast (fun v => k (f v)) z (fun v => x (f v))) :
    Reading (fun v => k (f v)) z (fun v => y (f v)) :=
  fun W g s j t => h W (f ∘ g) s j (t.trans (src.pull g))

theorem Reading.original {y : ∀ u, Assignment (Source.Packet.width (m u) (n u))}
    (h : Reading k x y) (a : Count k x n) :
    Fast k x (fun u => binary (List.ofFn (Source.Packet.project (m u) (y u)))) := by
  apply Fast.assignment a
  intro W f z j src idx
  have t := h W f z (fun w => Source.Packet.orig (m (f w)) (j w)) src idx
  intro g s
  apply (t.run.guard (s 1) (s 0)).congr
  intro w
  simp only [Source.Packet.project,Source.Packet.digit,decide_eq_true_eq]
  split <;> rfl

theorem Reading.copy (G : GapParameters) {B : ∀ u, Batch (n u)}
    {y : ∀ u, Assignment (G.pack (B u)).vars.size}
    (h : Reading k x y) (b : BatchTime k x B) (i : ∀ u, Fin (n u))
    (c : ∀ u, Fin ((G.pack (B u)).k (i u)))
    (a : Count k x (fun u => (i u).val)) (d : Count k x (fun u => (c u).val)) :
    Reading k x (fun u => (G.pack (B u)).project (i u) (y u) (c u)) := by
  intro W f z j src idx
  exact h W f z (fun w => (G.pack (B (f w))).vars.loc (i (f w)) (c (f w)) (j w))
    src (((b.pull src).varIndex G).loc _ _ _ (Pins.count_from a src) (Pins.count_from d src) idx)

end TriAPX.Program
