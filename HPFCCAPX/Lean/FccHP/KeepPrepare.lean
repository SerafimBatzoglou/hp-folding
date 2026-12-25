module

public import FccHP.KeepHole

/-! Skip the framed input and erase a unary time budget plus its terminator before starting the source machine. -/
@[expose] public section
namespace FccHP.Keep
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

variable (D : Device)

theorem scan (l u a : Data) :
    Run D ⟨.scan,dropTape l (pairBits u a)⟩
      ⟨.erase,dropTape ((pairBits u []).reverse ++ l) a⟩ (2*u.length+1) := by
  induction u generalizing l with
  | nil =>
    have e : step (driver D) ⟨.scan,dropTape l (false::a)⟩ =
        some ⟨.erase,dropTape (false::l) a⟩ := by
      simp [step,driver,dropTape_head_some,dropTape_move_right]
    exact stepsTo_cons _ e (stepsTo_zero _ _)
  | cons b u ih =>
    have e : step (driver D) ⟨.scan,dropTape l (true::b::pairBits u a)⟩ =
        some ⟨.skip,dropTape (true::l) (b::pairBits u a)⟩ := by
      simp [step,driver,dropTape_head_some,dropTape_move_right]
    have f : step (driver D) ⟨.skip,dropTape (true::l) (b::pairBits u a)⟩ =
        some ⟨.scan,dropTape (b::true::l) (pairBits u a)⟩ := by
      simp [step,driver,dropTape_move_right]
    have z := stepsTo_cons _ e (stepsTo_cons _ f (ih (b::true::l)))
    simpa [pairBits,List.append_assoc,Nat.mul_succ] using z

theorem erase (l a : Data) (n t : ℕ) :
    Run D ⟨.erase,buffered l n (Format.unaries t ++ a)⟩
      (wrapped D default (buffered l (n+t+1) a)) (2*(t+1)) := by
  have f (k : ℕ) (b : Bool) (r : Data) :
      (buffered l k (b::r)).head = some b := rfl
  induction t generalizing n with
  | zero =>
    have g : step (driver D) ⟨.erase,buffered l n (false::a)⟩ =
        some ⟨.finalMove,hole l n a⟩ := by simp [step,driver,f,erase_one]
    have z : step (driver D) ⟨.finalMove,hole l n a⟩ =
        some (wrapped D default (buffered l (n+1) a)) := by simp [step,driver,hole,wrapped]
    exact stepsTo_cons _ g (stepsTo_cons _ z (stepsTo_zero _ _))
  | succ t ih =>
    let r := Format.unaries t ++ a
    have g : step (driver D) ⟨.erase,buffered l n (true::r)⟩ =
        some ⟨.advance,hole l n r⟩ := by simp [step,driver,f,erase_one]
    have z : step (driver D) ⟨.advance,hole l n r⟩ =
        some ⟨.erase,buffered l (n+1) r⟩ := by simp [step,driver,hole]
    rw [show n+(t+1)+1 = n+1+t+1 by omega,Nat.mul_succ 2 (t+1)]
    exact stepsTo_cons _ g (stepsTo_cons _ z (ih (n+1)))
end FccHP.Keep
