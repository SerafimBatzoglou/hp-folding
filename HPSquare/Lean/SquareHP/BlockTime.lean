module

public import SquareHP.SixMarks

/-! Read one intervening block, beginning just after slot a and
    ending just after the second movement. Includes the initial block. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) {l j a x : ℕ}

def Precedes (a j : ℕ) := (a = 0 ∧ j = 0) ∨ a+4 = 33*j

theorem place_lt (l : ℕ) {i k : ℕ} (t : i < k) : P.place l i < P.place l k := by
  have := P.size.pitch_pos l
  have := slot_step P.size.baseLink (P.size.pitch l) t
  unfold place
  omega

theorem block_plain (hj : j ≤ P.size.countF l) (pre : Precedes a j)
    (lo : P.place l a + 1 ≤ x) (hi : x < P.startRank l j)
    (first : x ≠ P.place l (10+33*j))
    (codes : ∀ u, u ≤ 3 → x ≠ P.place l (number j u))
    (last : x ≠ P.place l (29+33*j)) : P.listStep l 2 x = 118 := by
  rw [listStep,Size.kind]
  split
  next eq =>
    let m := (x-P.size.baseLink)/P.size.pitch l
    have eq' : x = P.place l m := eq
    have left : a < m := by
      by_contra! bad
      exact Nat.not_lt_of_ge (eq'.le.trans (slot_mono _ _ bad)) lo
    have right : m ≤ 29+33*j := by
      by_contra! bad
      have := P.place_lt l bad
      unfold startRank at hi
      omega
    have f : m ≠ 10+33*j := fun u => first (eq'.trans (congrArg (P.place l) u))
    have g : m ≠ 29+33*j := fun u => last (eq'.trans (congrArg (P.place l) u))
    have c : ¬ (18 ≤ m%33 ∧ m%33 ≤ 21 ∧ m/33 ≤ P.size.countF l) := by
      intro b
      unfold Precedes at pre
      exact codes (m%33-18) (by omega)
        (eq'.trans (congrArg (P.place l) (show m = number j (m%33-18) by unfold number; omega)))
    change P.dist l 2 (kindAt (P.size.countF l) m) = 118
    unfold Precedes at pre
    unfold kindAt
    split_ifs <;> first | omega | rfl
  next => rfl

theorem block_sum (hj : j ≤ P.size.countF l) (pre : Precedes a j) :
    ∑ x ∈ Finset.Ico (P.place l a + 1) (P.startRank l j), P.listStep l 2 x =
      P.movement l j false + P.size.wNat + P.movement l j true +
        118*(P.startRank l j-(P.place l a+1)-6) := by
  have A : a < 10+33*j := by unfold Precedes at pre; omega
  have b := sum_six (P.listStep l 2)
    (show P.place l a + 1 ≤ P.place l (10+33*j) from P.place_lt l A)
    (P.place_lt l (show 10+33*j < number j 0 by unfold number; omega))
    (P.place_lt l (show number j 0 < number j 1 by unfold number; omega))
    (P.place_lt l (show number j 1 < number j 2 by unfold number; omega))
    (P.place_lt l (show number j 2 < number j 3 by unfold number; omega))
    (P.place_lt l (show number j 3 < 29+33*j by unfold number; omega))
    (show P.place l (29+33*j) < P.startRank l j from Nat.lt_succ_self _)
  have q := P.list_move l 2 hj
  have c (u : ℕ) (hu : u ≤ 3) :
      P.listStep l 2 (P.place l (number j u)) = P.size.codeLength 2 j u :=
    P.list_code l 2 hj hu
  have mo : P.listStep l 2 (P.place l (10+33*j)) = P.movement l j false := q.1
  have me : P.listStep l 2 (P.place l (29+33*j)) = P.movement l j true := q.2
  rw [b,mo,me,c 0 (by decide),c 1 (by decide),c 2 (by decide),c 3 le_rfl]
  · have := P.size.code_total hj
    omega
  · intro y h₁ h₂ u v w t r s
    apply P.block_plain hj pre h₁ h₂ u _ s
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> assumption

end SquareHP.Rails.Size.Plan
