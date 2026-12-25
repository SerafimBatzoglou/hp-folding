module

public import SquareHP.MiddleRows

/-! On the outside of either inner guard the full printed list has
    ordinary spacing, including the noncentral program lanes. -/
@[expose] public section
namespace SquareHP.Rails.Size
variable {s : Size} {i k l : ℕ}

theorem Program.ticks_mono (B : s.Program) (i : ℕ) : Monotone (B.ticks i) := by
  apply monotone_nat_of_le_succ
  intro x
  rw [B.tick_step]
  omega

theorem body_between (h : Program.Block l) (a : l ≤ i) (b : i ≤ l+4)
    (v : s.InBody l k) : s.baseLink ≤ k ∧ k ≤ s.rightLink i := by
  have := s.guard_ranks l
  unfold rightLink
  rw [h.width s i a b]
  unfold InBody at v
  omega

namespace Plan
variable (P : Plan)

theorem guard_kind (g : k < P.size.baseLink ∨ P.finish l < k) :
    P.size.kind l k = .plain := by
  rw [Size.kind]
  split
  next eq =>
    let a := (k-P.size.baseLink)/P.size.pitch l
    have left : P.size.baseLink ≤ k := by
      have e : k = slot P.size.baseLink (P.size.pitch l) a := eq
      unfold slot at e
      omega
    have b : P.finish l < k := by omega
    have big : 39+33*P.size.countF l < a := by
      by_contra! bad
      exact b.not_ge (eq.le.trans (slot_mono _ _ bad))
    change kindAt (P.size.countF l) a = .plain
    unfold kindAt
    split_ifs <;> first | omega | rfl
  next => rfl

theorem guard_spacing (a : i ≤ 20) (g : k < P.size.baseLink ∨ P.size.rightLink i ≤ k) :
    P.program.ticks i (k+1) = P.program.ticks i k + 118 := by
  rw [P.program.tick_step]
  congr 1
  have single (v : Single i) : P.program.intra i k = 118 := by
    rw [P.size.compact_row v] at g
    change P.intra i k = _
    unfold Single at v
    unfold intra
    split_ifs <;> omega
  rcases row_cases a with u|u|⟨l,r,h,t,rfl⟩
  · exact single (.inl u)
  · exact single (.inr u)
  rw [P.right_rank h t] at g
  rw [P.read h t,listStep,P.guard_kind (l := l) (k := k) (by omega)]
  rfl

end Plan
end SquareHP.Rails.Size
