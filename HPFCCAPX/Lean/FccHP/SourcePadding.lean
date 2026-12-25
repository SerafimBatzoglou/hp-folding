module

public import FccHP.SourceUnroll

/-! Give all variable-length candidates a fixed input width using the last one as a delimiter. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

def cutoff (w : Bits t) : ℕ :=
  (Finset.univ.filter (fun j => w j = true)).sup Fin.val

theorem below (w : Bits t) (i : ℕ) :
    i < cutoff w ↔ ∃ j, i < j.val ∧ w j = true := by
  simp only [cutoff,Finset.lt_sup_iff,Finset.mem_filter,Finset.mem_univ,true_and,and_comm]

theorem cutoff_le (w : Bits (k+1)) : cutoff w ≤ k := by
  by_contra! h
  obtain ⟨j,p,_⟩ := (below w k).mp h
  omega

def unpack (w : Bits t) : Data := (List.ofFn w).take (cutoff w)

theorem unpack_le (w : Bits (k+1)) : (unpack w).length ≤ k :=
  (List.length_take_le _ _).trans (cutoff_le w)

def pad (k : ℕ) (a : Data) : Bits (k+1) := fun j =>
  if j.val = a.length then true else a[j.val]?.getD false

theorem pad_cut (h : a.length ≤ k) : cutoff (pad k a) = a.length := by
  apply le_antisymm
  · by_contra! lt
    obtain ⟨j,g,e⟩ := (below _ _).mp lt
    simp [pad,g.ne',List.getElem?_eq_none g.le] at e
  by_contra! lt
  exact (lt_irrefl _) ((below _ _).mpr ⟨⟨a.length,by omega⟩,lt,by simp [pad]⟩)

theorem unpack_pad (h : a.length ≤ k) : unpack (pad k a) = a := by
  unfold unpack
  rw [pad_cut h]
  apply List.ext_getElem
  · simp; omega
  intro i _ hi
  rw [List.getElem_take,List.getElem_ofFn]
  simp [pad,hi.ne,hi]

theorem unpack_bit (w : Bits (k+1)) (i : ℕ) :
    (unpack w)[i]? =
      if h : i < k+1 then (if i < cutoff w then some (w ⟨i,h⟩) else none) else none := by
  simp only [unpack,List.getElem?_take,List.getElem?_ofFn]
  split_ifs <;> rfl

end FccHP.Source
