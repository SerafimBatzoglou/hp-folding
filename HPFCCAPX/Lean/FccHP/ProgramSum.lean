module

public import FccHP.ProgramProduct

/-! Run two total machines for a sum type. Only the selected result has to agree on its own component. -/
@[expose] public section
namespace FccHP.Program
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

theorem extend (f : X → S) {v : X → ℕ} (p : Value (fun x => src (f x)) v) :
    ∃ g, Value src g ∧ ∀ x, g (f x) = v x := by
  obtain ⟨w,h,e⟩ := p.word
  refine ⟨_,((input src).apply h).field 0,?_⟩
  intro x
  simp only [e x,single]

variable {U V : S → Type} (u : ∀ s, Number (U s)) (v : ∀ s, Number (V s))
  (y : ∀ s, U s ⊕ V s)

abbrev Left := {p : (s : S) × U s // y p.1 = Sum.inl p.2}
abbrev Right := {p : (s : S) × V s // y p.1 = Sum.inr p.2}

theorem casesOf (r : Value src (fun s => (u s).size))
    (p : Index src (fun s => (u s).sum (v s)) y)
    (a : Value (fun x : Left y => src x.val.1) (fun x => i x.val.1))
    (b : Value (fun x : Right y => src x.val.1) (fun x => i x.val.1)) :
    Value src i := by
  obtain ⟨f,h,e⟩ := extend (src := src) (fun x : Left y => x.val.1) a
  obtain ⟨g,k,w⟩ := extend (src := src) (fun x : Right y => x.val.1) b
  unfold Index at p
  refine ((p.lt r).choose h k).congr ?_
  intro s
  cases z : y s with
  | inl x =>
    change (if ((u s).id x).val < (u s).size then f s else g s) = i s
    rw [ite_eq_left ((u s).id x).isLt]
    exact e ⟨⟨s,x⟩,z⟩
  | inr x =>
    change (if (u s).size + ((v s).id x).val < (u s).size then f s else g s) = i s
    rw [ite_eq_right (not_lt.mpr (Nat.le_add_right (u s).size ((v s).id x).val))]
    exact w ⟨⟨s,x⟩,z⟩

end FccHP.Program
