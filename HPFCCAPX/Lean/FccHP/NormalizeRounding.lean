module

public import FccHP.NormalizeFibers

/-! Global number of edits is bounded by twice the port disagreements across all fibers. -/
@[expose] public section
namespace FccHP.Normalize
open Expander Mix Power
variable {V X I A : Type} {m n N r D : ℕ}

variable [DecidableEq V] (name : Fin n → V)

variable [DecidableEq A] (M : Menu A) (u : Fin n → A)

def localValues (v : V) := fun i => u (index name v i)

def round (v : V) := winner M (localValues name u v)

def edits := Finset.univ.filter (fun x => u x ≠ round name M u (name x))

theorem round_constant (f : V → A) (x : Fin n) :
    round name M (f ∘ name) (name x) = f (name x) := by
  by_contra ne
  let v := name x
  let g := localValues name (f ∘ name) v
  have eq (i) : g i = f v := by simp [g,localValues,name_index]
  have empty : group g (winner M g) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i h
    exact ne (((Finset.mem_filter.mp h).2).symm.trans (eq i))
  obtain ⟨i,_⟩ := (number name v).surjective ⟨x,rfl⟩
  have pos : 0 < (group g (f v)).card := Finset.card_pos.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq i⟩⟩
  have h := largest M g (f v)
  rw [empty,Finset.card_empty] at h
  exact (Nat.not_le.mpr pos) h

variable [Fintype V] (L : ∀ k, Equiv.Perm (Fin k × Fin D))

theorem edits_sum :
    (edits name M u).card = ∑ v, (changed M (localValues name u v)).card := by
  unfold edits changed
  simp only [Finset.card_filter]
  rw [← Fintype.sum_sigma']
  symm
  refine Fintype.sum_equiv (identify name) _ _ ?_
  rintro ⟨v,i⟩
  change _ = if u (index name v i) ≠ round name M u (name (index name v i)) then 1 else 0
  rw [name_index name v i]; rfl

theorem breaks_sum :
    (broken u (wire name L)).card =
    ∑ v, (broken (localValues name u v) (L (width name v))).card := by
  unfold broken
  simp only [Finset.card_filter]
  rw [← Fintype.sum_sigma']
  symm
  refine Fintype.sum_equiv (ports name D) _ _ ?_
  rintro ⟨v,e⟩
  rw [route]
  rfl

theorem rounding [Fintype A] (expand : ∀ k, Cuts (L k)) :
    (edits name M u).card ≤ 2*(broken u (wire name L)).card := by
  rw [edits_sum,breaks_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => uniform _ _ _ (expand _)

end FccHP.Normalize
