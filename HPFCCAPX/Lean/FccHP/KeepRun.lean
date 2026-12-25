module

public import FccHP.KeepFill

/-! Whole wrapped simulation. The length of the new unary field is at most twice the given budget. -/
@[expose] public section
namespace FccHP.Keep
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

def packet (u : Data) (t : ℕ) (v : Data) := pairBits u (Format.unaries t ++ v)

theorem complete (D : Device) (u : Data)
    (e : MachineOutputsInTime D.M (tapeSymbols v) (tapeSymbols a) t) :
    ∃ n, n ≤ 2*t ∧ MachineOutputsInTime (driver D) (tapeSymbols (packet u t v))
      (tapeSymbols (packet u n a)) (7*(packet u t v).length+8) := by
  let l := (pairBits u []).reverse
  have len : l.length = 2*u.length+1 := by simp [l,pairBits_length]
  have p : l ≠ [] := by intro h; rw [h] at len; simp at len
  obtain ⟨q,k,b,h,halt⟩ := e
  change StepsTo (step D.M) ⟨default,Tape.mk₁ (tapeSymbols v)⟩
    ⟨q,Tape.mk₁ (tapeSymbols a)⟩ k at h
  rw [← dropTape_start,← dropTape_start] at h
  rw [← dropTape_start] at halt
  obtain ⟨y,m,w,g,z,i⟩ := follow (D := D) h (enter l v (t+1)) (by omega)
  obtain _|n := m
  · omega
  have eq : y = buffered l (n+1) a := leave g
  subst y
  have r := scan D [] u (Format.unaries t ++ v)
  rw [List.append_nil] at r
  have s := erase D l v 0 t
  rw [zero_add] at s
  have x := finish D l a n p q halt
  have o : l.reverse ++ (Format.unaries n ++ a) = packet u n a := by
    simp [l,packet,pairBits,List.append_assoc]
  rw [o] at x
  refine ⟨n,by omega,.stop,l.length+2+2*n+2+k+2*(t+1)+(2*u.length+1),?_,?_,by rfl⟩
  · simp only [packet,pairBits_length,unary,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  · change StepsTo (step (driver D)) ⟨.scan,Tape.mk₁ (tapeSymbols (packet u t v))⟩
      ⟨.stop,Tape.mk₁ (tapeSymbols (packet u n a))⟩ _
    rw [← dropTape_start,← dropTape_start]
    exact stepsTo_trans _ r (stepsTo_trans _ s (stepsTo_trans _ w x))
end FccHP.Keep
