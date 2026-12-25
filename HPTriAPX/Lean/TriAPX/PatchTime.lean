module
public import TriAPX.RowTime

/-! Finite disjunction over the six scheduled row directions, with
variable-length search over the strips in each row. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch
variable {U R : Type} {k : U → R} {x : U → Tape}

theorem Check.fixed {I : Type} [Finite I] (p : U → I → Prop)
    (h : ∀ i, Check k x (fun u => p u i)) : Check k x (fun u => ∃ i, p u i) := by
  classical
  let := Fintype.ofFinite I
  have q (s : Finset I) : Check k x (fun u => ∃ i ∈ s, p u i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,Fast.const k x [false],fun _ => by simp⟩
    | @insert i s _ ih => exact ((h i).or ih).iff fun _ => by simp
  exact (q Finset.univ).iff fun _ => by simp

namespace Rows
variable {n : U → ℕ} {M : ∀ u, Schedule (n u)}

structure Times (k : U → R) (x : U → Tape) {n : U → ℕ} (M : ∀ u, Schedule (n u)) :
    Prop where
  size : Count k x n
  span : Count k x (fun u => (M u).s)
  start : ∀ d t, Count k x (fun u => (M u).start d t)

theorem Times.finish (h : Times k x M) (d : Fin 3) (t : Bool) :
    Count k x (fun u => (M u).finish d t) := (h.start d t).add (stop d h.size)

theorem Times.scan (h : Times k x M) : Scan k x (fun u => (M u).table) := by
  refine ⟨h.span,?_⟩
  intro V f z p src q
  let a := fun (v : V) (d : Fin 3) (b : Bool) (i : Fin (n (f v))) =>
    p v ((M (f v)).atRow d (side d b) i) ((text d (n (f v))).tag i)
  apply Check.iff (p := fun v => ∃ d b i, a v d b i) _ (fun v => ?_)
  · apply Check.fixed
    intro d
    apply Check.fixed
    intro b
    apply Check.some (fun v => Numbering.fin (n (f v))) _ (Pins.count_from h.size src)
    intro W g y j t idx
    have s := t.trans (src.pull g)
    have b₀ := position d (j := j) (Pins.count_from (f := f ∘ g) h.size s) idx (side d b)
    exact q W g y _ _ t ((Pins.count_from (f := f ∘ g) (h.start d (side d b)) s).add b₀)
      (labels d idx)
  constructor
  · rintro ⟨d,b,i,e⟩
    exact ⟨((d,i),b),e⟩
  rintro ⟨⟨⟨d,i⟩,b⟩,e⟩
  exact ⟨d,b,i,e⟩

end Rows
end TriAPX.Program
