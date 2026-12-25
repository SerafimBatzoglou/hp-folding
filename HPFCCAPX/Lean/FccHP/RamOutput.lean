module

public import FccHP.RamCompute
public import NPComplete.RAMToTM.Generic.UnaryWriter

/-! A prefix-free natural output with a leading zero and a final true delimiter. -/
@[expose] public section
namespace FccHP.Machine
open Scan Format NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i n : ℕ} {σ τ υ : Store} {e ρ : Env} {x y : Term}

open NPComplete.BitEncoding

def encode (n : ℕ) := encodeNat (n+1)

theorem encode_length (n : ℕ) : (encode n).length = n+2 := encodeNat_length _

theorem encode_ends (n : ℕ) : ∃ l, encode n = l ++ [true] := by
  unfold encode
  suffices ∀ k, ∃ l, encodeNat k = l ++ [true] from this _
  intro k
  induction k with
  | zero => exact ⟨[],rfl⟩
  | succ k ih =>
    obtain ⟨l,e⟩ := ih
    exact ⟨false :: l,by simp [encodeNat_succ,e]⟩

theorem encode_inj : Function.Injective encode :=
  fun _ _ h => Nat.succ.inj (encodeNat_injective h)

def setup := Program.seq (.assign 1 (.const 0)) (.assign 6 (.add (.reg 6) (.const 1)))

def output := Program.seq setup
  (.seq (writeUnaryProgAt 8 1 6) (.assign 0 (.const 8)))

theorem output_free : ScanFree output :=
  ⟨⟨trivial,trivial⟩,scanFree_writeUnaryProgAt _ _ _,trivial⟩

theorem setup_val (σ : Store) :
    setup.eval σ 1 = 0 ∧ setup.eval σ 6 = σ 6 + 1 := by
  simp [setup,Expr.eval,writeReg]

theorem output_bound (h : 100 + σ 6 ≤ B) : ProgramBoundedIn B σ output := by
  refine ⟨?_,writeUnaryProgAt_bounded (by decide) (by omega) (by omega) (by omega)
    (by omega) (by omega) ?_,?_⟩
  · simp [setup,ProgramBoundedIn,ExprBoundedIn,Expr.eval,writeReg]; omega
  · rw [(setup_val _).1,(setup_val _).2]; omega
  exact ⟨by omega,show 8 ≤ B by omega⟩

structure Published (σ : Store) (v : ℕ) : Prop where
  addr : σ 0 = 8
  len : σ 1 = (encode v).length
  bits : BitsFrom σ 8 (encode v)

theorem publish (σ : Store) : Published (output.eval σ) (σ 6) := by
  have w := writeUnaryProgAt_correct (base := 8) (c := 1) (k := 6)
    (σ := setup.eval σ) (by decide) (by omega) (by omega)
  rw [(setup_val σ).1,(setup_val σ).2] at w
  simp only [zero_add,add_zero] at w
  rw [output,eval_seq,eval_seq,eval_assign]
  refine ⟨by simp [Expr.eval],?_,?_⟩
  · rw [writeReg_diff _ _ _ _ (by decide),w.1,encode_length]
  intro i h
  rw [writeReg_diff _ _ _ _ (by omega)]
  exact w.2.1 i h

end FccHP.Machine
