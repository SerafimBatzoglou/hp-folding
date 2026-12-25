module

public import FccHP.OrbitSim

/-! A run of n rounds with individual time bound t takes at most n(t+3)+2 steps, including the final empty round. -/
@[expose] public section
namespace FccHP.Orbit
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

theorem cycle (D : Device)
    (e : MachineOutputsInTime D.M (tapeSymbols u) (tapeSymbols v) t) :
    ∃ k ≤ t+3, Run D (atTest D (true::u)) (atTest D v) k := by
  obtain ⟨q,k,b,h,g⟩ := e
  have f : step (loop D) (lift D ⟨q,Tape.mk₁ (tapeSymbols v)⟩) = some (atTest D v) := by
    simp [step,loop,lift,atTest,step_eq_none_iff.mp g,Tape.write_self,dropTape_start]
  exact ⟨_,show k+1+2 ≤ t+3 by omega,stepsTo_trans _ (enter D u)
    (TM2to1.stepsTo_succ _ (lifted (D := D) h) f)⟩

def frame (s : ℕ → Data) (n i : ℕ) := decide (i < n) :: s i

theorem many (D : Device) (s : ℕ → Data)
    (h : ∀ i < n, MachineOutputsInTime D.M (tapeSymbols (s i))
      (tapeSymbols (frame s n (i+1))) t) (i : ℕ) (e : i ≤ n) :
    ∃ k ≤ (n-i)*(t+3)+2, Run D (atTest D (frame s n i))
      ⟨.stop,Tape.mk₁ (tapeSymbols (s n))⟩ k := by
  induction e using Nat.decreasingInduction with
  | self =>
    simp only [Nat.sub_self,zero_mul,zero_add,frame,lt_self_iff_false,decide_false]
    exact ⟨2,le_rfl,leave D _⟩
  | of_succ i p ih =>
    obtain ⟨k,g,a⟩ := ih
    obtain ⟨r,b,c⟩ := cycle D (h i p)
    have v : frame s n i = true :: s i := by simp [frame,p]
    rw [v]
    refine ⟨k+r,?_,stepsTo_trans _ c a⟩
    rw [show n-i = n-(i+1)+1 by omega,Nat.succ_mul]
    omega

theorem run (D : Device) (s : ℕ → Data)
    (h : ∀ i < n, MachineOutputsInTime D.M (tapeSymbols (s i))
      (tapeSymbols (frame s n (i+1))) t) :
    MachineOutputsInTime (loop D) (tapeSymbols (frame s n 0)) (tapeSymbols (s n)) (n*(t+3)+2) := by
  obtain ⟨k,b,e⟩ := many D s h 0 (Nat.zero_le _)
  refine ⟨.stop,k,b,?_,by rfl⟩
  unfold atTest at e
  rw [dropTape_start] at e
  exact e
end FccHP.Orbit
