module
public import TriAPX.DecisionBridge

/-! Uniform Boolean tests on the stack machine. Keep a logical
predicate as specification, with execution proved by the Fast witness. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify

def Check {U R : Type} (k : U → R) (x : U → Tape) (p : U → Prop) :=
  ∃ b : U → Bool, Fast k x (fun u => [b u]) ∧ ∀ u, b u = true ↔ p u

namespace Check
variable {U V R : Type} {k : U → R} {x : U → Tape} {p q : U → Prop}
  {a b : U → ℕ}

theorem bit {t : U → Bool} (h : Check k x p) (e : ∀ u, t u = true ↔ p u) :
    Fast k x (fun u => [t u]) := by
  obtain ⟨y,f,g⟩ := h
  exact f.congr fun u => congrArg (fun z => [z]) (Bool.eq_iff_iff.mpr ((g u).trans (e u).symm))

theorem run [DecidablePred p] (h : Check k x p) :
    Fast k x (fun u => [decide (p u)]) := h.bit (fun _ => decide_eq_true_iff)

theorem iff (h : Check k x p) (e : ∀ u, p u ↔ q u) : Check k x q :=
  (funext fun u => propext (e u)) ▸ h

theorem pull (h : Check k x p) {f : V → U} {z : V → Tape}
    (src : Fast (fun v => k (f v)) z (fun v => x (f v))) :
    Check (fun v => k (f v)) z (fun v => p (f v)) := by
  obtain ⟨y,b,e⟩ := h
  exact ⟨_,src.trans (b.pull f),fun v => e (f v)⟩

theorem le (s : Count k x a) (t : Count k x b) : Check k x (fun u => a u ≤ b u) :=
  ⟨_,s.le t,fun _ => decide_eq_true_iff⟩

theorem eq (s : Count k x a) (t : Count k x b) : Check k x (fun u => a u = b u) :=
  ⟨_,s.eq t,fun _ => decide_eq_true_iff⟩

theorem and (h : Check k x p) (g : Check k x q) : Check k x (fun u => p u ∧ q u) := by
  obtain ⟨a,s,e⟩ := h
  obtain ⟨b,t,d⟩ := g
  exact ⟨_,s.andBits t,fun u => by rw [Bool.and_eq_true,e,d]⟩

theorem or (h : Check k x p) (g : Check k x q) : Check k x (fun u => p u ∨ q u) := by
  obtain ⟨a,s,e⟩ := h
  obtain ⟨b,t,d⟩ := g
  exact ⟨_,s.orBits t,fun u => by rw [Bool.or_eq_true,e,d]⟩

theorem some {A : U → Type} (v : ∀ u, Numbering (A u)) (r : ∀ u, A u → Prop)
    (n : Count k x (fun u => (v u).n))
    (h : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, A (f w)),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => ((v (f w)).idx (j w)).val) →
      Check (fun w => k (f w)) z (fun w => r (f w) (j w))) :
    Check k x (fun u => ∃ j, r u j) := by
  classical
  let : ∀ u, Fintype (A u) := fun u => Fintype.ofEquiv _ (v u).idx.symm
  have a := Count.filter v r n fun W f z j src t =>
    (h W f z j src t).bit (fun _ => decide_eq_true_iff)
  exact ⟨_,a.pos,fun u => by simp [Finset.card_pos,Finset.Nonempty]⟩

end Check
end TriAPX.Program
