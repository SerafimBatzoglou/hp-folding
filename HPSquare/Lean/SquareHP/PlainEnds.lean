module

public import SquareHP.OuterTicks

/-! The ordinary gaps before and after the outside movements.
    Keep every intermediate H rank on all lanes. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) {l x : ℕ}

theorem outside_plain (r : ℕ)
    (w : (P.size.guards/2 ≤ x ∧ x < P.place l 10) ∨
      (P.startRank l (P.size.countF l) ≤ x ∧ x < P.finish l)) :
    P.listStep l r x = 118 := by
  rw [listStep,Size.kind]
  split
  next eq =>
    let m := (x-P.size.baseLink)/P.size.pitch l
    have e : x = P.place l m := eq
    have range : (0 < m ∧ m < 10) ∨
        (29+33*P.size.countF l < m ∧ m < 39+33*P.size.countF l) := by
      rcases w with ⟨a,b⟩|⟨a,b⟩
      · left
        constructor
        · rw [P.guard_eq] at a
          by_contra! bad
          rw [Nat.eq_zero_of_le_zero bad,place,slot,Nat.zero_mul,Nat.add_zero] at e
          omega
        by_contra! bad
        exact Nat.not_lt_of_ge ((slot_mono _ _ bad).trans e.ge) b
      right
      constructor
      · by_contra! bad
        exact Nat.not_lt_of_ge (e.le.trans (slot_mono _ _ bad)) a
      by_contra! bad
      exact Nat.not_lt_of_ge ((slot_mono _ _ bad).trans e.ge) b
    change P.dist l r (kindAt (P.size.countF l) m) = 118
    unfold kindAt
    split_ifs <;> first | omega | rfl
  next => rfl

end SquareHP.Rails.Size.Plan

namespace SquareHP.Draw
variable {c : Times} {a b : ℕ}

theorem straight_ranks (E : Finset ℕ) (x y : ℤ) (h : a ≤ b)
    (steps : ∀ r, r ≤ 4 → ∀ i, a ≤ i → i < b → c r (i+1) = c r i + 118) :
    Spelled c E a b (eastPort x y) (eastPort (x+118*((b:ℤ)-a)) y)
      (eastLine x (x+118*((b:ℤ)-a)) y) := by
  let v : Positions := fun r i => eastPort (x+118*((i:ℤ)-a)) y r
  refine ⟨h,v,⟨?_,?_⟩,?_,fun _ _ _ _ => east_rack _ _⟩
  · intro r j
    have tick (i) (l : a ≤ i) (u : i ≤ b) :
        (c r i:ℤ) = c r a+118*((i:ℤ)-a) := by
      induction i, l using Nat.le_induction with
      | base => omega
      | succ i l ih =>
        have := ih (by omega)
        rw [steps r j i l u]
        omega
    let f (t : ℕ) := eastPort (x+((t:ℤ)-c r a)) y r
    refine ⟨f,?_,?_,?_,?_⟩
    · intro i l u
      have := tick i l u
      unfold f v
      congr 2; omega
    · intro t _ _
      apply neighbor
      dsimp only [f,eastPort]
      omega
    · intro t u _ l _ eq
      have u' := congrArg Prod.fst eq
      dsimp only [f,eastPort] at u'
      omega
    intro t l u
    have := tick b h le_rfl
    dsimp only [eastLine,horiz,f,eastPort]
    omega
  · unfold eastLine horiz
    intros; omega
  intro r _
  simp only [v,sub_self,mul_zero,add_zero,and_self]

end SquareHP.Draw

namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance) (E : Finset ℕ) (x y : ℤ)

theorem leading_line :
    Spelled (A.plan.timer 10) E (A.s.guards/2) (A.outerBefore 0)
      (eastPort 0 y) (eastPort 3422 y) (eastLine 0 3422 y) := by
  have e := A.outer_first
  have d := straight_ranks (c := A.plan.timer 10) (a := A.s.guards/2) (b := A.outerBefore 0)
    E 0 y (by omega) (fun r _ i l u => by
      rw [A.plan.timer_next,A.plan.outside_plain r (.inl ⟨l,u⟩)])
  rwa [show (0:ℤ)+118*((A.outerBefore 0:ℤ)-↑(A.s.guards/2)) = 3422 by omega] at d

theorem trailing_line :
    Spelled (A.plan.timer 10) E (A.plan.startRank 10 A.s.groups) (A.plan.finish 10)
      (eastPort (x-3422) y) (eastPort x y) (eastLine (x-3422) x y) := by
  have e := A.outer_finish
  have d := straight_ranks (c := A.plan.timer 10) (a := A.plan.startRank 10 A.s.groups)
    (b := A.plan.finish 10) E (x-3422) y (by omega) (fun r _ i l u => by
      rw [A.plan.timer_next,A.plan.outside_plain r (.inr ⟨l,u⟩)])
  rwa [show x-3422+118*((A.plan.finish 10:ℤ)-↑(A.plan.startRank 10 A.s.groups)) = x by omega] at d

end SquareHP.Rails.Instance
