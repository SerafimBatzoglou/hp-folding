module

public import FccHP.Window

/-! Capacity on two panels. We reserve 20k consecutive axial positions
and take the first k sites of each disjoint alternating prefix. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {N k : ℕ} {l u : ℤ} {α : Type}
  {S : Finset α} {P : α → ℕ → Site}

def Panel.Starts (a : f.Panel N) (l u : ℤ) (k : ℕ) (y : Site) :=
  ∃ z j : ℤ, l ≤ z ∧ z ≤ u ∧ -1 ≤ j ∧ j ≤ 20*(k : ℤ) ∧ a.Pair z j y

theorem capacity (a b : f.Panel N)
    (short : 20*(u+1-l) ≤ (k : ℤ)) (length : 2 ≤ k)
    (room : -(N : ℤ) < l ∧ u < N) (wide : 21*k < N)
    (d : DisjointWalks S P k) (h : ∀ t ∈ S, f.Alternating k (P t))
    (start : ∀ t ∈ S, a.Starts l u k (P t 0) ∨ b.Starts l u k (P t 0)) :
    S.card < 5*(20*k) := by
  let I := Finset.Icc l u
  let J := Finset.Icc (-1-(k : ℤ)) (20*k+k)
  let A := a.window I J ∪ b.window I J
  let G := a.gates l u J ∪ b.gates l u J
  have use (t : α) (m : t ∈ S) : Uses (P t) k A G := by
    have visit (v : f.Panel N) (e : v.Starts l u k (P t 0)) :
        Uses (P t) k (v.window I J) (v.gates l u J) := by
      obtain ⟨z,j,i,g,r,s,p⟩ := e
      exact v.uses (h _ m) p ⟨i,g⟩ ⟨r,s⟩ room (by omega)
    rcases start _ m with q|q
    · exact (visit a q).mono Finset.subset_union_left Finset.subset_union_left
    · exact (visit b q).mono Finset.subset_union_right Finset.subset_union_right
  have count := congestion d use
  have A' : A.card ≤ 4*(I.card*J.card) := by
    apply (Finset.card_union_le _ _).trans
    have e := a.window_card I J
    have r := b.window_card I J
    omega
  have G' : G.card ≤ 4*J.card := by
    apply (Finset.card_union_le _ _).trans
    have e := a.gates_card l u J
    have r := b.gates_card l u J
    omega
  have m : 20*I.card ≤ k := by unfold I; rw [Int.card_Icc]; omega
  have j : J.card ≤ 23*k := by unfold J; rw [Int.card_Icc]; omega
  have bd : S.card*k ≤ 4*J.card*(I.card+k) := by
    rw [Nat.mul_add,show 4*J.card*I.card = 4*(I.card*J.card) by ac_rfl]
    exact count.trans (Nat.add_le_add A' (Nat.mul_le_mul_right _ G'))
  apply Nat.lt_of_mul_lt_mul_right (a := k)
  apply Nat.lt_of_mul_lt_mul_left (a := 20)
  apply (Nat.mul_le_mul_left 20 bd).trans_lt
  rw [show 20*(4*J.card*(I.card+k)) = (4*J.card)*(20*(I.card+k)) by ac_rfl]
  apply (Nat.mul_le_mul (show 4*J.card ≤ 92*k by omega)
    (show 20*(I.card+k) ≤ 21*k by omega)).trans_lt
  rw [show 92*k*(21*k) = (92*21*k)*k by ac_rfl,
      show 20*(5*(20*k)*k) = (20*5*20*k)*k by ac_rfl]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

end FccHP.Fold
