module

public import SquareHP.FillBijection

/-! Choose a physical bijection for every token and cover with at
    most three changed token labels per missing matching frame. -/
@[expose] public section
namespace SquareHP.Rails.Instance
variable (A : Instance)

structure Assignment where
  chosen : Finset ℕ
  sub : chosen ⊆ A.stock.F
  count : chosen.card = A.s.q
  token : ↥(A.slots chosen) ≃ ↥A.stock.T
  cover : ↥A.stock.C ≃ ↥(A.stock.F \ chosen)

namespace Assignment
variable {A} (P : A.Assignment)

def place (i : ℕ) :=
  if h : i ∈ A.stock.T then (P.token.symm ⟨i,h⟩).val else (0,i)

def wrong := A.stock.T.filter fun i => (P.place i).2 ≠ i

theorem slot {i : ℕ} (m : i ∈ A.stock.T) : P.place i ∈ A.slots P.chosen := by
  rw [place,dite_eq_left m]
  exact Subtype.property _

theorem destination {i : ℕ} (m : i ∈ A.stock.T) : (P.place i).2 ∈ A.stock.T :=
  A.slot_tokens P.sub (P.slot m)

theorem injective : Set.InjOn P.place (↑A.stock.T) := by
  intro i h j k same
  change i ∈ A.stock.T at h
  change j ∈ A.stock.T at k
  rw [place,place,dite_eq_left h,dite_eq_left k] at same
  exact congrArg (fun x : ↥A.stock.T => x.val) (P.token.symm.injective (Subtype.ext same))

theorem mismatch {M : Finset ℕ}
    (fixed : ∀ x : ↥(A.slots P.chosen), x.val ∈ A.slots M → (P.token x).val = x.val.2)
    {i : ℕ} (h : i ∈ P.wrong) : P.place i ∉ A.slots M := by
  intro hit
  obtain ⟨m,b⟩ := Finset.mem_filter.mp h
  rw [place,dite_eq_left m] at hit b
  have := fixed (P.token.symm ⟨i,m⟩) hit
  rw [Equiv.apply_symm_apply] at this
  exact b this.symm

theorem loss {M : Finset ℕ} (sub : M ⊆ P.chosen)
    (fixed : ∀ x : ↥(A.slots P.chosen), x.val ∈ A.slots M → (P.token x).val = x.val.2) :
    P.wrong.card ≤ 3*(A.s.q-M.card) := by
  have u : A.slots M ⊆ A.slots P.chosen := by
    intro x h
    obtain ⟨a,b⟩ := A.slot_iff.mp h
    exact A.slot_iff.mpr ⟨sub a,b⟩
  have cost : P.wrong.card ≤ (A.slots P.chosen \ A.slots M).card := by
    apply Finset.card_le_card_of_injOn P.place
    · intro i h
      exact Finset.mem_sdiff.mpr ⟨P.slot (Finset.mem_filter.mp h).1,P.mismatch fixed h⟩
    intro i h j k
    exact P.injective (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp k).1
  rw [Finset.card_sdiff_of_subset u,A.slot_card P.sub,A.slot_card (sub.trans P.sub),P.count] at cost
  omega

end Assignment

theorem assign {M : Finset ℕ} (m : A.Feasible M) :
    ∃ P : A.Assignment, M ⊆ P.chosen ∧ P.wrong.card ≤ 3*(A.s.q-M.card) := by
  obtain ⟨S,h,u,t⟩ := A.enlarge m
  have sub : A.slots M ⊆ A.slots S := by
    intro x w
    obtain ⟨a,b⟩ := A.slot_iff.mp w
    exact A.slot_iff.mpr ⟨h a,b⟩
  have eq : (A.slots S).card = A.stock.T.card := by rw [A.slot_card u,t,A.counts.2.1]
  obtain ⟨g,k⟩ := fill_bijection Prod.snd eq sub (A.slot_tokens (A.feasible_sub m)) (A.reserved m)
  have e : A.stock.C.card = (A.stock.F \ S).card := by
    rw [Finset.card_sdiff_of_subset u,t,← A.counts.2.2]
    omega
  let P : A.Assignment := ⟨S,u,t,g,Finset.equivOfCardEq e⟩
  exact ⟨P,h,P.loss h k⟩

end SquareHP.Rails.Instance
