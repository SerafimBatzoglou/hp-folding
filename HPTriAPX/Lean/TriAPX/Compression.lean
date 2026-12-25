module
public import TriAPX.CodeTest

/-! Delete the forced coordinates and count the remaining choices. This
is common to the suffix recurrence and greedy selection of distinct blocks. -/
@[expose] public section
namespace TriAPX.Code
open Finset

variable {n a : ℕ} {D : Pairs}

def free (a n : ℕ) (D : Pairs) := Ico a n \ D.image Prod.snd

theorem free_size (hd : D ∈ diagrams (Ico a n)) :
    (free a n D).card = n-a-D.card := by
  have sub : D.image Prod.snd ⊆ Ico a n := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    exact (members hd he).2
  have ord : Chain D := (mem_filter.mp hd).2
  rw [free,card_sdiff_of_subset sub,Nat.card_Ico,card_image_iff.mpr ord.snd]

/-- Reading x away from the target positions of D suffices to
recover the whole word in B. -/
def Recover (B : Finset (Tile n)) (D : Pairs) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, (∀ i < n, i ∉ D.image Prod.snd → read x i = read y i) → x = y

theorem compress {B : Finset (Tile n)} {P : Finset (Tile a)}
    (hd : D ∈ diagrams (Ico a n)) (pre : ∀ x ∈ B, cut x a ∈ P)
    (rc : Recover B D) : B.card ≤ P.card * q^(n-a-D.card) := by
  let f (x : Tile n) : Tile a × (↥(free a n D) → Sym) :=
    (cut x a,fun i => read x i.val)
  have sz : B.card ≤ (P ×ˢ (univ : Finset (↥(free a n D) → Sym))).card := by
    refine card_le_card_of_injOn f (fun x hx =>
      mem_product.mpr ⟨pre x hx,mem_univ _⟩) ?_
    intro x hx y hy eq
    obtain ⟨u,v⟩ := Prod.mk.inj eq
    refine rc x hx y hy ?_
    intro i hi h
    by_cases lt : i < a
    · exact congrFun u ⟨i,lt⟩
    exact congrFun v ⟨i,mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega,hi⟩,h⟩⟩
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_coe,free_size hd,
    Fintype.card_fin] at sz
  exact sz

theorem compress_all {P : Finset (Tile a)} {b : ℕ} (B : Pairs → Finset (Tile n))
    (save : ∀ D ∈ diagrams (Ico a n), (B D).Nonempty →
      256*(n-a-D.card) ≤ b*(n-a))
    (pre : ∀ D ∈ diagrams (Ico a n), ∀ x ∈ B D, cut x a ∈ P)
    (rc : ∀ D ∈ diagrams (Ico a n), Recover (B D) D) :
    ((diagrams (Ico a n)).biUnion B).card ≤ P.card * (2^(b+2))^(n-a) := by
  have bd (D) (hd : D ∈ diagrams (Ico a n)) : (B D).card ≤ P.card * 2^(b*(n-a)) := by
    by_cases nz : (B D).Nonempty
    · apply (compress hd (pre D hd) (rc D hd)).trans
      rw [q,← Nat.pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (save D hd nz))
    rw [not_nonempty_iff_eq_empty.mp nz,card_empty]
    exact Nat.zero_le _
  have t := count (Ico a n)
  rw [Nat.card_Ico] at t
  apply (card_biUnion_le_card_mul _ B _ bd).trans
  apply (Nat.mul_le_mul_right _ t).trans
  rw [Nat.mul_left_comm,← Nat.pow_add,← Nat.pow_mul,
    Nat.add_mul, Nat.add_comm (2*(n-a))]

theorem all_size (n : ℕ) : (univ : Finset (Tile n)).card = q^n := by
  rw [card_univ,Fintype.card_fun,Fintype.card_fin n,Fintype.card_fin q]

theorem no_prefix : (univ : Finset (Tile 0)).card = 1 := by
  exact (all_size 0).trans (Nat.pow_zero q)

end TriAPX.Code
