module
public import TriAPX.TestTime

/-! Search positioned triples with any uniform predicate of the
position and marker size. The order of enumeration does not matter. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify

def Query {U R : Type} (k : U → R) (x : U → Tape) (p : U → ℕ → ℕ → Prop) :=
  ∀ (W : Type) (f : W → U) (z : W → Tape) (a b : W → ℕ),
    Fast (fun w => k (f w)) z (fun w => x (f w)) →
    Count (fun w => k (f w)) z a → Count (fun w => k (f w)) z b →
    Check (fun w => k (f w)) z (fun w => p (f w) (a w) (b w))

structure Scan {U R : Type} (k : U → R) (x : U → Tape) {A : U → Type}
    (B : ∀ u, Triples (A u)) : Prop where
  span : Count k x (fun u => (B u).s)
  find : ∀ (V : Type) (f : V → U) (z : V → Tape) (p : V → ℕ → ℕ → Prop),
    Fast (fun v => k (f v)) z (fun v => x (f v)) →
    Query (fun v => k (f v)) z p →
    Check (fun v => k (f v)) z (fun v => ∃ a, p v ((B (f v)).pos a) ((B (f v)).tag a))

namespace Scan
variable {U V R : Type} {k : U → R} {x : U → Tape} {A : U → Type} {B : ∀ u, Triples (A u)}

theorem pull (h : Scan k x B) {f : V → U} {z : V → Tape}
    (src : Fast (fun v => k (f v)) z (fun v => x (f v))) :
    Scan (fun v => k (f v)) z (fun v => B (f v)) :=
  ⟨Pins.count_from h.span src, fun W g y p t =>
    h.find W (f ∘ g) y p (t.trans (src.pull g))⟩

theorem indexed (v : ∀ u, Numbering (A u))
    (span : Count k x (fun u => (B u).s)) (size : Count k x (fun u => (v u).n))
    (get : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, A (f w)),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => ((v (f w)).idx (j w)).val) →
      Count (fun w => k (f w)) z (fun w => (B (f w)).pos (j w)) ∧
      Count (fun w => k (f w)) z (fun w => (B (f w)).tag (j w))) :
    Scan k x B := by
  refine ⟨span,?_⟩
  intro V f z p src q
  apply Check.some (fun i => v (f i)) _ (Pins.count_from size src)
  intro W g y j t idx
  obtain ⟨a,b⟩ := get W (f ∘ g) y j (t.trans (src.pull g)) idx
  exact q W g y _ _ t a b

end Scan
end TriAPX.Program
