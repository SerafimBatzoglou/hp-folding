module

public import SquareHP.ListInterface

/-! Print the exact binary word from the spacings, including the final P tail. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify
variable {U R : Type} {k : U → R} {x : U → Tape}

theorem count_range {n : U → ℕ} (l : Count k x n) (d : U → ℕ → ℕ)
    (h : ∀ (V : Type) (f : V → U) (z : V → Tape) (i : ∀ v, Fin (n (f v))),
      Fast (fun v => k (f v)) z (fun v => x (f v)) →
      Count (fun v => k (f v)) z (fun v => (i v).val) →
      Count (fun v => k (f v)) z (fun v => d (f v) (i v).val)) :
    Count k x (fun u => ∑ j ∈ Finset.range (n u), d u j) := by
  have c : Counts k x (fun u (i : Fin (n u)) => d u i.val) := Table.ofFn l h
  apply c.sum.congr
  intro u
  exact Fin.sum_univ_eq_sum_range (d u) (n u)

variable {a b : U → ℕ} {s : ∀ u, Spacers (a u) (b u)}
structure Spaced (k : U → R) (x : U → Tape) (s : ∀ u, Spacers (a u) (b u)) : Prop where
  size : Count k x (fun u => a u + b u)
  lead : Count k x (fun u => (s u).lead)
  gap : ∀ (V : Type) (f : V → U) (z : V → Tape) (i : V → ℕ),
    Fast (fun v => k (f v)) z (fun v => x (f v)) → Count (fun v => k (f v)) z i →
    Count (fun v => k (f v)) z (fun v => (s (f v)).gap (i v))

theorem Spaced.tick (h : Spaced k x s) {i : U → ℕ} (l : Count k x i) :
    Count k x (fun u => (s u).tick (i u)) :=
  h.lead.add (count_range l (fun u => (s u).gap)
    (fun V f z j => h.gap V f z (fun v => (j v).val)))

theorem Spaced.take (h : Spaced k x s) {V : Type} (f : V → U) {z : V → Tape}
    (src : Fast (fun v => k (f v)) z (fun v => x (f v))) :
    Spaced (fun v => k (f v)) z (fun v => s (f v)) :=
  ⟨src.trans (h.size.pull f),src.trans (h.lead.pull f),
    fun W g y i a => h.gap W (f ∘ g) y i (a.trans (src.pull g))⟩

theorem Spaced.print (h : Spaced k x s) :
    Fast k x (fun u => binary (bits (s u).word)) := by
  simp only [bits, Spacers.word, List.map_ofFn, Function.comp_def]
  apply Fast.assignment (h.tick h.size).succ
  intro V f z i src idx
  have d := h.take f src
  have t := Fast.someIndex (k := fun v => k (f v)) (x := z)
    (fun v => Numbering.fin (a (f v)+b (f v)))
    (fun v j => (s (f v)).tick j.val = (i v).val) d.size
    (fun _ g _ j r l => ((d.take g r).tick (i := fun w => (j w).val) l).eq (r.trans (idx.pull g)))
  have c := (Selects.bit t).map fun b => if b then (1 : Fin 2) else 0
  simpa [ite_eq_left_iff] using c

end SquareHP.Binary.IO
