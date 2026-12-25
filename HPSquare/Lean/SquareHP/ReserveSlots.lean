module

public import SquareHP.Soundness

/-! On the drawing side, reserve the three correct wells of each
    chosen matching frame. Slot identities include the frame label. -/
@[expose] public section
namespace SquareHP.Rails.Instance
variable (A : Instance) {M S : Finset ℕ} {i j : ℕ}

theorem feasible_sub (m : A.Feasible M) : M ⊆ A.stock.F :=
  fun k h => A.frame_iff.mpr (m.1 k h)

theorem feasible_bound (m : A.Feasible M) : M.card ≤ A.s.q := by
  rw [← Finset.card_range A.s.q]
  apply Finset.card_le_card_of_injOn A.X
  · intro k h
    exact Finset.mem_range.mpr (A.valid k (m.1 k h)).1
  intro k u l w eq
  exact by_contra fun n => (m.2 k u l w n).1 eq

theorem disjoint_triples (m : A.Feasible M) (a : i ∈ M) (b : j ∈ M) (n : i ≠ j) :
    Disjoint (A.stock.triple i) (A.stock.triple j) := by
  have := A.valid i (m.1 i a)
  have := A.valid j (m.1 j b)
  have := m.2 i a j b n
  apply Finset.disjoint_left.mpr
  intro x h k
  simp only [Strip.Inventory.triple,stock,Finset.mem_insert,Finset.mem_singleton] at h k
  omega

def slots (S : Finset ℕ) := S.biUnion (fun i => ({i} : Finset ℕ) ×ˢ A.stock.triple i)

theorem slot_iff {t : ℕ × ℕ} : t ∈ A.slots S ↔ t.1 ∈ S ∧ t.2 ∈ A.stock.triple t.1 := by
  simp only [slots,Finset.mem_biUnion,Finset.mem_product,Finset.mem_singleton]
  constructor
  · rintro ⟨k,h,eq,b⟩
    exact eq.symm ▸ (show k ∈ S ∧ t.2 ∈ A.stock.triple k from ⟨h,b⟩)
  exact fun h => ⟨t.1,h.1,rfl,h.2⟩

theorem slot_card (h : S ⊆ A.stock.F) : (A.slots S).card = 3*S.card := by
  have d : (↑S : Set ℕ).PairwiseDisjoint (fun i => ({i} : Finset ℕ) ×ˢ A.stock.triple i) := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro x a b
    exact ne ((Finset.mem_singleton.mp (Finset.mem_product.mp a).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp b).1))
  have one (i) (m : i ∈ S) : (({i} : Finset ℕ) ×ˢ A.stock.triple i).card = 3 := by
    rw [Finset.card_product,Finset.card_singleton,one_mul,A.fixed.three (h m)]
  rw [slots,Finset.card_biUnion d,Finset.sum_congr rfl one,Finset.sum_const,smul_eq_mul,mul_comm]

theorem slot_tokens (h : S ⊆ A.stock.F) :
    Set.MapsTo Prod.snd (↑(A.slots S) : Set (ℕ × ℕ)) (↑A.stock.T) := by
  intro t m
  obtain ⟨a,b⟩ := A.slot_iff.mp m
  obtain ⟨u,v,w⟩ := A.tokens (h a)
  simp only [Strip.Inventory.triple,Finset.mem_insert,Finset.mem_singleton] at b
  rcases b with e|e|e <;> rw [e] <;> assumption

theorem reserved (m : A.Feasible M) : Set.InjOn Prod.snd (↑(A.slots M) : Set (ℕ × ℕ)) := by
  intro x h y k eq
  obtain ⟨u,a⟩ := A.slot_iff.mp h
  obtain ⟨v,b⟩ := A.slot_iff.mp k
  apply Prod.ext _ eq
  exact by_contra fun n => Finset.disjoint_left.mp (A.disjoint_triples m u v n) a (eq.symm ▸ b)

theorem enlarge (m : A.Feasible M) : ∃ S, M ⊆ S ∧ S ⊆ A.stock.F ∧ S.card = A.s.q :=
  Finset.exists_subsuperset_card_eq (A.feasible_sub m) (A.feasible_bound m)
    (by rw [A.counts.1]; exact A.s.enough)

end SquareHP.Rails.Instance
