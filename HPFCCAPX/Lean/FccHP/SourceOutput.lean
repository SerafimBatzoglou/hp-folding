module

public import FccHP.SourceStart

/-! An output bit at every tape index through L+T, with a closed bound for all gates. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

variable {D : Device} {d : ℕ} (idx : Cell D ≃ Fin d)

def outputs (u : Data) (k L T : ℕ) : Bus (k+1) (Fin (L+T+1)) :=
  let r := radius L T
  let b := unroll idx (boot idx u k r) T
  b.layer (Equiv.refl _) (fun i => observeBit idx (loc r i.val) (fun s => s.getD false))

def gateBound (k d L T : ℕ) :=
  let r := radius L T
  startCost r d k + T * layerCost r d + (L+T+1)*(1+d*(1+1))

theorem output_size (u : Data) (k L T : ℕ) :
    (outputs idx u k L T).bank.n ≤ gateBound k d L T := by
  exact (Bus.layer_bound _ _ _ (fun i => observeBit_size idx _ _)).trans
    (Nat.add_le_add_right ((unroll_size _ _ _).trans
      (Nat.add_le_add_right (boot_size _ _ _ _) _)) _)

theorem output_eq {L T : ℕ} (w : Bits (k+1)) (u out : Data)
    (h : MachineOutputsInTime D.M (tapeSymbols (pairBits u (unpack w))) (tapeSymbols out) T)
    (le : (pairBits u (unpack w)).length ≤ L) (i : Fin (L+T+1)) :
    (outputs idx u k L T).read w i = out[i.val]?.getD false := by
  have e := unroll_eq idx (boot_eq idx w u (radius L T)) T
  unfold tracksBits at e
  unfold outputs
  rw [Bus.layer_eq,e,observeBit_eq]
  exact congrArg (fun s : Symbol => s.getD false) ((result_exact D h le).2 i.val (by omega))

end FccHP.Source
