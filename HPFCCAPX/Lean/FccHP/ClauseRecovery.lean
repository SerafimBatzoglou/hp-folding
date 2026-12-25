module

public import FccHP.ClauseDecode

/-! Charge each failed clause to a missing first-part slot. A variable
slot pays for at most B clauses, and a private slot for just one. -/
@[expose] public section
namespace FccHP.Clause
variable {v l B : ℕ} {F : Formula v l} {x y : Occ l} {a : Fin v → Bool}

variable {L : Finset (Fin (21*l))} {k : Fin l}

def affected (F : Formula v l) : Pair l → Finset (Fin l)
  | .inl x => (fiber F (F.name x)).image Prod.fst
  | .inr x => {x.1}

theorem affected_bound (h : Bounded F B) (pos : 1 ≤ B) (u : Pair l) :
    (affected F u).card ≤ B := by
  cases u with
  | inl x => exact Finset.card_image_le.trans (h _)
  | inr x => simpa [affected] using pos

theorem localize (h : Torus.Matching (scheme F) L) :
    failures F (decode F L) ⊆ (holes F L).biUnion (affected F) := by
  intro k hk
  have bad := (Finset.mem_filter.mp hk).2
  by_cases t : Sum.inr (k,0) ∈ holes F L
  · exact Finset.mem_biUnion.mpr ⟨_,t,by simp [affected]⟩
  obtain ⟨d,a⟩ := has_special t
  have n : ¬ clean F L (F.name (k,d)) := fun ok => bad ⟨d,correct h ok a⟩
  unfold clean at n
  push Not at n
  obtain ⟨x,e,u⟩ := n
  refine Finset.mem_biUnion.mpr ⟨_,u,Finset.mem_image.mpr ⟨(k,d),?_,rfl⟩⟩
  simp [fiber,e]

theorem recovery (h : Torus.Matching (scheme F) L) (bd : Bounded F B) (pos : 1 ≤ B) :
    (failures F (decode F L)).card ≤ B*(6*l-L.card) := by
  have t := (Finset.card_le_card (localize h)).trans Finset.card_biUnion_le
  have e : ∑ u ∈ holes F L, (affected F u).card ≤ ∑ _ ∈ holes F L, B :=
    Finset.sum_le_sum (fun u _ => affected_bound bd pos u)
  simpa [hole_count h,mul_comm] using t.trans e

theorem relative_loss (h : Torus.Matching (scheme F) L) (bd : Bounded F B) (pos : 1 ≤ B)
    {K : ℕ} (few : 6*B*K*(6*l-L.card) < 6*l) :
    K*(failures F (decode F L)).card < l := by
  have t := Nat.mul_le_mul_left K (recovery h bd pos)
  rw [← Nat.mul_assoc, Nat.mul_comm K B] at t
  rw [Nat.mul_assoc 6, Nat.mul_assoc 6] at few
  omega

end FccHP.Clause
