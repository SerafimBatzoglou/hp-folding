module
public import TriAPX.SortedPacket

/-! An original variable is confined to the packets of its old
occurrences. Each new variable is private to one packet. -/
@[expose] public section
namespace TriAPX.Source.Packet
open Finset
variable {n v d : ℕ} (F : CubicHP.Clause.Formula n v)

def owners : Address n v → Finset (Fin n)
  | .inl x => (CubicHP.Clause.fiber F x).image Prod.fst
  | .inr (.inl (i,_)) => {i}
  | .inr (.inr (i,_)) => {i}

theorem bound (h : CubicHP.Clause.Bounded F d) (x : Address n v) : (owners F x).card ≤ d+1 := by
  rcases x with x|⟨i,j⟩|⟨i,j⟩
  · exact card_image_le.trans ((h x).trans (Nat.le_succ _))
  · simp [owners]
  simp [owners]

theorem belongs {i : Fin n} {u : Row} {x : Fin (width n v)}
    (m : x ∈ (clause F i u).vars) : i ∈ owners F ((col n v).symm x) := by
  rcases u with a|⟨j,b⟩
  · simp only [clause,main,Clause.vars,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> simp [proxy,owners]
  simp only [clause,check,Clause.vars,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · rw [orig,Equiv.symm_apply_apply,owners]
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  · simp [proxy,owners]
  simp [pad,owners]

theorem degree (h : CubicHP.Clause.Bounded F d) : (formula F).Bounded ((d+1)*7) := by
  refine ⟨by omega,?_⟩
  intro x
  let S := owners F ((col n v).symm x)
  have m : (formula F).occurrences x ⊆ (S ×ˢ (univ : Finset Row)).image (row n) := by
    intro r u
    obtain ⟨⟨i,a⟩,rfl⟩ := (row n).surjective r
    have g := (mem_filter.mp u).2
    rw [atRow] at g
    exact mem_image.mpr ⟨(i,a),mem_product.mpr ⟨belongs F g,mem_univ _⟩,rfl⟩
  apply (card_le_card m).trans
  apply card_image_le.trans
  rw [card_product,card_univ,show Fintype.card Row = 7 by
    simp only [Row,Bit,CubicHP.Clause.Bit,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]]
  exact Nat.mul_le_mul_right _ (bound F h _)

end TriAPX.Source.Packet
