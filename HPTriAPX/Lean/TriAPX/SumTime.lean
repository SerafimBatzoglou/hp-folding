module
public import TriAPX.ScaleTime

/-! Sum a varying number of signed terms by tabulating both unary
parts. This proves time bounds for prefix clocks without a guessed
bound on intermediate accumulators. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Finset
variable {U R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}

theorem tally (a : Count k x n) (b : ∀ u, Fin (n u) → ℕ)
    (item : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, Fin (n (f w))),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => (j w).val) →
      Count (fun w => k (f w)) z (fun w => b (f w) (j w))) :
    Count k x (fun u => ∑ i, b u i) := by
  have t := Table.ofFn (y := fun u i => unary (b u i)) a item
  apply (Count.len t.joined).congr
  intro u
  rw [List.length_flatten,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_def,unary_length]

theorem Signed.sum (a : Count k x n) (b : ∀ u, Fin (n u) → ℤ)
    (item : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, Fin (n (f w))),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => (j w).val) →
      Signed (fun w => k (f w)) z (fun w => b (f w) (j w))) :
    Signed k x (fun u => ∑ i, b u i) := by
  have p := tally a (fun u i => (b u i).toNat) fun W f z j s t => (item W f z j s t).pos
  have q := tally a (fun u i => (-(b u i)).toNat) fun W f z j s t => (item W f z j s t).neg
  apply pair p q
  intro u
  rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by omega)

theorem Signed.prefix (a : Count k x n) (b : U → ℕ → ℤ)
    (item : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, Fin (n (f w))),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => (j w).val) →
      Signed (fun w => k (f w)) z (fun w => b (f w) (j w).val)) :
    Signed k x (fun u => ∑ i ∈ range (n u), b u i) :=
  (Signed.sum a (fun u i => b u i.val) item).congr fun u =>
    Fin.sum_univ_eq_sum_range (b u) (n u)

end TriAPX.Program
