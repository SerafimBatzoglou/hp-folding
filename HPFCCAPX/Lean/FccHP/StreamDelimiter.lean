module

public import FccHP.StreamRealize

/-! The number of positions with a later one is the exact unpadded length, including the all-zero input. -/
@[expose] public section
namespace FccHP.Stream
open Scan Format Machine NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i j n : ℕ} {σ τ υ : Store} {f : ℕ → ℕ} {p : Program}

def later : Term :=
  .loop 1 (.len true) (.op .both (.op .lt (.reg 0) (.reg 1)) (.bit true (.reg 1)))

def beforeLast : Term := .loop 0 (.len true) (.op .lt (.num 0) later)

def readBits (a : Data) : Protect.Bits a.length := fun j => a.get j

theorem marked (u a : Data) (e : Env) :
    0 < later.eval u a e ↔ e 0 < Source.cutoff (readBits a) := by
  rw [Source.below]
  simp only [later,Term.eval,Op.apply,Function.update_self,
    Function.update_of_ne (by decide : 0 ≠ 1),↓reduceIte]
  rw [Nat.pos_iff_ne_zero,ne_eq,Finset.sum_eq_zero_iff]
  simp [flag,readBits,cell]
  exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,Finset.mem_univ _,h⟩⟩

theorem count (n k : ℕ) (h : k ≤ n) :
    (∑ i : Fin n, flag (i.val < k)) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun i => flag (i < k))]
  rw [← Finset.sum_subset (Finset.range_mono h)]
  · simp [flag,Finset.filter_true_of_mem]
  intro j _ v
  simp [flag,Finset.mem_range.mpr.mt v]

theorem length (u a : Data) : answer beforeLast u a = Source.cutoff (readBits a) := by
  have h : Source.cutoff (readBits a) ≤ a.length := by
    by_contra! lt
    obtain ⟨i,v,_⟩ := (Source.below _ _).mp lt
    omega
  simp only [answer,beforeLast,Term.eval,Op.apply]
  rw [← count a.length _ h]
  apply Finset.sum_congr rfl
  intro j _
  simp only [flag,marked,Function.update_self]

end FccHP.Stream
