module
public import TriAPX.VariablePower

/-! Uniform products of a parameter-bounded number of polynomial
magnitudes. Prefix accumulators are bounded even if a later term is zero. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Finset
variable {U V R : Type} {k : U → R} {x : U → Tape} {n m : U → ℕ}

def valueAt {n : ℕ} (b : Fin n → ℕ) (j : ℕ) := if h : j < n then b ⟨j,h⟩ else 0

theorem valueAt_sum {n : ℕ} (b : Fin n → ℕ) (j : ℕ) : valueAt b j ≤ (∑ i, b i)+1 := by
  unfold valueAt
  split
  · apply Nat.le_succ_of_le
    exact single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ _)
  exact Nat.zero_le _

theorem valueAt_prod {n : ℕ} (b : Fin n → ℕ) :
    (∏ i ∈ range n, valueAt b i) = ∏ i, b i := by
  rw [←Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl fun i _ => by simp [valueAt]

namespace Counts
variable {b : ∀ u, Fin (n u) → ℕ} (h : Counts k x b)
include h

theorem any (a : Count k x n) (j : Count k x m) :
    Count k x (fun u => valueAt (b u) (m u)) := by
  have t := Table.ofFn (y := fun u i => unary (b u i)) a h
  apply (t.read j).congr
  intro u
  rw [List.getElem?_ofFn]
  dsimp only [valueAt]
  split <;> rfl

theorem product (a : Count k x n) (p : ParameterBound k n) :
    Count k x (fun u => ∏ i, b u i) := by
  let v := fun u i => ∏ j ∈ range i, valueAt (b u) j
  let s := fun u i => unary (v u i)
  have bd := p.power (h.sum a).succ a (fun _ => Nat.succ_pos _)
  have z : Count k x (fun u => v u (n u)) := by
    apply Fast.fold (a := s) a
    · exact (Count.const _ _ 1).congr fun _ => by simp [v]
    · apply bd.bound.range (v := v)
      intro u i e
      have g := prod_le_pow_card (range i) (valueAt (b u)) ((∑ j, b u j)+1)
        (fun j _ => valueAt_sum (b u) j)
      rw [card_range] at g
      exact g.trans (Nat.pow_le_pow_right (Nat.succ_pos _) e)
    have t : Count _ _ (fun w : Stack.Visit n => v w.1 w.2.val) := Advance.state k x n s
    have l := (h.pull (Advance.source k x n s)).any (a.atStep (s := s) n)
      (Advance.index k x n s)
    exact (t.mul l).congr fun _ => (prod_range_succ _ _).symm
  exact z.congr fun _ => valueAt_prod _

theorem except (a : Count k x n) (p : ParameterBound k n)
    (j : ∀ u, Fin (n u)) (idx : Count k x (fun u => (j u).val)) :
    Count k x (fun u => ∏ i ∈ univ.erase (j u), b u i) := by
  have e : Counts k x (fun u i => if i ≠ j u then b u i else 1) := by
    intro W f z i src t
    have c := (Check.eq t (Pins.count_from idx src)).opposite
    exact (c.iff fun _ => not_congr Fin.ext_iff.symm).select
      (h W f z i src t) (.const _ _ 1)
  apply (e.product a p).congr
  intro u
  rw [←prod_filter]
  exact prod_congr (by ext; simp) (fun _ _ => rfl)

end Counts
end TriAPX.Program
