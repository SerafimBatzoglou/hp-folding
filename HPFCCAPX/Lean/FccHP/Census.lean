module

public import FccHP.Crossing

/-! Total slack in the strip and the number of overlong paths. -/
@[expose] public section
namespace FccHP
variable {w : Word} {f : Fold w} {k M N D : ℕ} {z t L U r s : ℤ}
  {A S : Finset (Piece w k M)}

namespace Piece

def exactLength (A : Finset (Piece w k M)) (D : ℕ) := A.filter fun b => b.len = D

theorem excess (sub : A ⊆ S) (few : S.card ≤ A.card+4) (minLen : ∀ b ∈ A, D ≤ b.len)
    (total : ∑ b ∈ S, b.len ≤ D*(S.card+M)) :
    (∑ b ∈ A, (b.len-D)) ≤ D*(M+4) ∧
    S.card ≤ (exactLength A D).card + D*(M+4)+4 := by
  have eq : (∑ b ∈ A, (b.len-D)) + D*A.card = ∑ b ∈ A, b.len := by
    have c : (∑ _b ∈ A, D) = D*A.card := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
    rw [← c,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b m => Nat.sub_add_cancel (minLen b m))
  have bound : (∑ b ∈ A, (b.len-D)) ≤ D*(M+4) := by
    have l := (Finset.sum_le_sum_of_subset (f := fun b => b.len) sub).trans total
    have r := Nat.mul_le_mul_left D (show S.card+M ≤ M+4+A.card by omega)
    rw [Nat.mul_add D (M+4)] at r
    omega
  have paid : (A.filter fun b => ¬ b.len = D).card ≤ ∑ b ∈ A, (b.len-D) := by
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro b h
    have := minLen b h
    split <;> omega
  have count := Finset.card_filter_add_card_filter_not (s := A) (fun b => b.len = D)
  unfold exactLength
  exact ⟨bound,by omega⟩

end Piece

namespace Fold.Panel
variable (a : f.Panel N)

open scoped Classical in
noncomputable def reached (S : Finset (Piece w k M)) (s : ℤ) :=
  S.filter fun b => a.Arrives b s

theorem reached_mem {b : Piece w k M} : b ∈ a.reached S s ↔ b ∈ S ∧ a.Arrives b s := by
  classical
  exact Finset.mem_filter

structure Census (a : f.Panel N) (k M : ℕ) (r s L U : ℤ) (D : ℕ) where
  sent : Finset (Piece w k M)
  count : sent.card = (Finset.Icc L U).card
  starts : ∀ b ∈ sent, a.Emitted b r L U
  missed : sent.card ≤ (a.reached sent s).card+4
  lower : ∀ b ∈ a.reached sent s, D ≤ b.len
  excess : (∑ b ∈ a.reached sent s, (b.len-D)) ≤ D*(M+4)
  few : sent.card ≤ (Piece.exactLength (a.reached sent s) D).card + D*(M+4)+4

theorem census (ord : L ≤ U) (mr : Margin N M r)
    (pad : -(N : ℤ)+M ≤ L ∧ U ≤ (N : ℤ)-M)
    (size : 2*(Finset.Icc z t).card = D)
    (send : ∀ j, L ≤ j → j ≤ U → ∃ b : Piece w k M, f.pos b.start = a.outer r j)
    {E : Finset Site} (small : E.card ≤ 4)
    (cross : ∀ b : Piece w k M, a.Emitted b r L U →
      a.Confined z t b.len (f.prefixPath b.start) ∧ (a.Arrives b s ∨ f.pos b.finish ∈ E))
    (lower : ∀ b : Piece w k M, a.Emitted b r L U → a.Arrives b s → D ≤ b.len) :
    Nonempty (a.Census k M r s L U D) := by
  classical
  obtain ⟨S,c,h⟩ := a.family send
  have sub : a.reached S s ⊆ S := fun _ m => (a.reached_mem.mp m).1
  have misses : (S \ a.reached S s).card ≤ 4 := by
    apply le_trans _ small
    apply Finset.card_le_card_of_injOn _ _ (Piece.ends_injective f k M).injOn
    intro b m
    obtain ⟨b1,b2⟩ := Finset.mem_sdiff.mp m
    exact (cross b (h b b1)).2.resolve_left (fun e => b2 (a.reached_mem.mpr ⟨b1,e⟩))
  have few : S.card ≤ (a.reached S s).card+4 := by
    have := Finset.card_sdiff_add_card_eq_card sub
    omega
  have lo (b) (m : b ∈ a.reached S s) : D ≤ b.len :=
    lower b (h b (sub m)) (a.reached_mem.mp m).2
  have sum := a.capacity_bound ord mr pad h (fun b m => (cross b (h b m)).1)
  rw [size,← c] at sum
  have e := Piece.excess sub few lo sum
  exact ⟨S,c,h,few,lo,e.1,e.2⟩

end Fold.Panel
end FccHP
