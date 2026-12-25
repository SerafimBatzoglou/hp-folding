module
public import Ratio.Ledger

/-! Exactly one contribution per chain-neighbor P. In particular a
singleton in HPH cannot be counted twice. -/
@[expose] public section
namespace Ratio
open Letter Finset

def ph : Test := fun a b => decide (a = P ∧ b = H)
def hp : Test := fun a b => decide (a = H ∧ b = P)

def touched (w : Word) : Finset ℕ :=
  steps ph w ∪ (steps hp w).image Nat.succ

theorem touched_head (a b : Letter) (w : Word) :
    touched (a::b::w) =
      if ph a b then insert 0 ((touched (b::w)).image Nat.succ)
      else if hp a b then insert 1 ((touched (b::w)).image Nat.succ)
      else (touched (b::w)).image Nat.succ := by
  unfold touched
  rw [steps_cons,steps_cons hp a b,image_union]
  cases a <;> cases b <;> simp [hp,ph,image_insert]

theorem touched_pp (n : ℕ) (w : Word) :
    (touched (polar (n+1) w)).card = (touched (P::w)).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (touched (P::P::polar n w)).card = _
    rw [touched_head]
    simpa [ph,hp,polar,card_image_of_injective _ Nat.succ_injective] using ih

theorem touched_ph (w : Word) :
    (touched (P::H::w)).card = (touched (H::w)).card + 1 := by
  rw [touched_head]
  simp [ph,card_image_of_injective _ Nat.succ_injective]

def portsDue : Flag → ℕ
  | .zero => 0
  | .short => 1
  | .long => 2

theorem touched_gap (n : ℕ) (w : Word) :
    (touched (H::polar n (H::w))).card = (touched (H::w)).card + portsDue (flag n) := by
  cases n with
  | zero =>
    rw [polar,touched_head]
    simp [ph,hp,flag,portsDue,card_image_of_injective _ Nat.succ_injective]
  | succ n =>
    rw [polar,touched_head]
    have e : (touched (P::polar n (H::w))).card = (touched (H::w)).card + 1 :=
      (touched_pp n (H::w)).trans (touched_ph w)
    let T := touched (P::polar n (H::w))
    change T.card = _ at e
    change (if ph H P then insert 0 (T.image Nat.succ)
      else if hp H P then insert 1 (T.image Nat.succ) else _).card = _
    simp only [ph,hp,decide_eq_true_eq,reduceCtorEq,and_self,↓reduceIte]
    cases n with
    | zero =>
      have m : 1 ∈ T.image Nat.succ := by
        apply mem_image.mpr
        exact ⟨0,by simp [T,polar,touched,mem_steps,ph],rfl⟩
      rw [insert_eq_of_mem m,card_image_of_injective _ Nat.succ_injective,e]
      rfl
    | succ n =>
      have m : 1 ∉ T.image Nat.succ := by
        simp [T,polar,touched,mem_steps,ph]
      rw [card_insert_of_notMem m,card_image_of_injective _ Nat.succ_injective,e]
      rfl

def demand (w : Flags) : ℕ := (w.map portsDue).sum
def zeros (w : Flags) : ℕ := w.count .zero

theorem touched_core (ns : List ℕ) (r : ℕ) :
    demand (ns.map flag) ≤ (touched (H::after ns r)).card := by
  induction ns with
  | nil => simp [demand]
  | cons n ns ih =>
    rw [after,touched_gap]
    simp only [demand,List.map_cons,List.sum_cons] at *
    omega

theorem touched_lower (l : ℕ) (ns : List ℕ) (r : ℕ) :
    demand (ns.map flag) ≤ (touched (spell l ns r)).card := by
  have := touched_core ns r
  cases l with
  | zero => exact this
  | succ l => rw [spell,touched_pp,touched_ph]; omega

theorem joined_polar (l : ℕ) (w : Word) :
    (steps joined (polar l w)).card = (steps joined w).card := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [polar,← ih]
    cases polar l w with
    | nil => simp [steps_nil,steps_one]
    | cons b w => rw [steps_card]; simp [joined]

theorem joined_core (ns : List ℕ) (r : ℕ) :
    (steps joined (H::after ns r)).card = zeros (ns.map flag) := by
  induction ns with
  | nil =>
    have e := joined_polar r []
    cases r with
    | zero => simp [after,polar,steps_one,zeros]
    | succ r =>
      rw [after,polar,steps_card]
      simp [polar,steps_nil] at e
      simp [e,zeros,joined]
  | cons n ns ih =>
    rw [after]
    have p := joined_polar n (H::after ns r)
    cases n with
    | zero =>
      rw [polar,steps_card,ih]
      simp [zeros,flag,joined]
    | succ n =>
      rw [polar,steps_card]
      rw [polar,ih] at p
      cases n <;> simp [p,zeros,flag,joined]

theorem bonds_spell (l : ℕ) (ns : List ℕ) (r : ℕ) :
    (bonds (spell l ns r)).card = zeros (ns.map flag) := by
  rw [bonds_card,spell,joined_polar,joined_core]

end Ratio
