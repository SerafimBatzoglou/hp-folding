module

public import SquareHP.Lists

/-! Complete 21-row word generator for the integer schedule parameters.
    The wall span is computed from the central row of the lower rail. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan)

/-- The anchor ranks begin immediately after the first guard run. -/
def coreSteps := Finset.Ico (P.size.guards/2) (P.size.guards/2+P.size.anchor-1)
def S := 400*P.Z + ∑ x ∈ P.coreSteps, P.listStep 4 2 x

theorem core_size : P.coreSteps.card = P.size.anchor-1 := by
  rw [coreSteps,Nat.card_Ico]
  have := P.size.lower
  unfold anchor
  omega

theorem legal_S : Legal P.S := by
  have ev (U : Finset ℕ) : (∑ x ∈ U, P.listStep 4 2 x)%2 = 0 := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert x s h ih =>
      rw [Finset.sum_insert h]
      have := (P.legal_listStep 4 2 x).2
      omega
  have := ev P.coreSteps
  unfold Legal S Z
  omega

def bridge (r : ℕ) :=
  if r = 0 then 3*P.S
  else if r = 1 then P.S^2
  else if r = 9 then P.S+2*(50*P.Z+2000*P.size.wNat)+2*(25*P.Z)
  else if r = 15 then P.S+2*(50*P.Z+4000*P.size.wNat)+2*(75*P.Z)
  else P.S

theorem legal_bridge (r : ℕ) : Legal (P.bridge r) := by
  have a := P.legal_S
  have b := legal_square a
  unfold Legal at *
  unfold bridge
  split_ifs <;> omega

def intra (r x : ℕ) :=
  if 4 ≤ r ∧ r ≤ 8 then P.listStep 4 (r-4) x
  else if 10 ≤ r ∧ r ≤ 14 then P.listStep 10 (r-10) x
  else if 16 ≤ r ∧ r ≤ 20 then P.listStep 16 (r-16) x
  else if x = P.size.baseLink then P.bridge r else 118

theorem legal (r x : ℕ) : Legal (P.intra r x) := by
  unfold intra
  split_ifs
  · exact P.legal_listStep _ _ _
  · exact P.legal_listStep _ _ _
  · exact P.legal_listStep _ _ _
  · exact P.legal_bridge _
  · unfold Legal
    decide

def program : P.size.Program where
  intra := P.intra
  S := P.S
  ordinary r _ x _ := P.legal r x
  evenS := P.legal_S.2

theorem read {l r : ℕ} (h : Program.Block l) (p : r ≤ 4) :
    P.program.intra (l+r) = P.listStep l r := by
  change P.intra (l+r) = _
  funext x
  rcases h with rfl|rfl|rfl <;> unfold intra <;>
    split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]

theorem rules {l : ℕ} (h : Program.Block l) : P.program.ListRules l := by
  have a := P.read h (show 0 ≤ 4 by decide)
  rw [Nat.add_zero] at a
  constructor
  · rw [a]
    exact P.list_boundary _ _ true (by decide)
  · rw [P.read h (show 1 ≤ 4 by decide)]
    exact P.list_inner _ _ (by decide)
  · rw [P.read h (show 2 ≤ 4 by decide)]
    exact P.list_boundary _ _ false (by decide)
  · rw [P.read h (show 3 ≤ 4 by decide)]
    exact P.list_inner _ _ (by decide)
  · rw [P.read h (show 4 ≤ 4 from le_rfl)]
    exact P.list_boundary _ _ true (by decide)

def word := P.program.schedule.tape.word

variable (f : Fold P.word)
  (low : 672*(P.size.ceiling-f.score) < P.size.mobile) {l j : ℕ}

/-- Both rails synchronize on all blocks of any low-loss fold of the
    generated word. There are no unverified geometry or schedule inputs. -/
theorem rail_sync (rail : l = 4 ∨ l = 16) (hj : j ≤ 4) :
    P.program.Synced f low (l := l) (by unfold Program.Block; omega) j :=
  P.program.recover_rail f low (l := l) (by unfold Program.Block; omega)
    (P.rules (l := l) (by unfold Program.Block; omega)) (by omega) hj

theorem mobile_sync (h : Program.Block 10) (hj : j ≤ P.size.groups)
    (a : P.program.Cheap f low h 1 j) (b : P.program.Cheap f low h 3 j) :
    P.program.Synced f low h j :=
  P.program.recover f low h (P.rules h) hj a b

end SquareHP.Rails.Size.Plan
