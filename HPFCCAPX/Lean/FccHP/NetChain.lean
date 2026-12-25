module

public import FccHP.SeriesGate

/-! After the alternatives of a disjunction, one false gate and a reversed chain of OR gates complete the formula. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

def combine (t n k m i : ℕ) : Node :=
  ⟨t+n+(m-i)*k-1, t+n+m*k+i, (· || ·)⟩

def chain (t n k m : ℕ) := List.ofFn fun i : Fin m => combine t n k m i.val

theorem chain_succ (t n k m : ℕ) :
    chain t n k (m+1) = chain t (n+k) k m ++
      [⟨t+n+k-1,t+(n+k)+m*(k+1),(· || ·)⟩] := by
  unfold chain
  rw [List.ofFn_succ',List.concat_eq_append]
  apply congrArg₂ List.append
  · apply congrArg List.ofFn
    funext j
    simp only [combine,Fin.val_castSucc,Nat.succ_mul,
      show m+1-j.val = (m-j.val)+1 by omega]
    congr 1 <;> omega
  simp only [combine,Fin.val_last,Nat.succ_mul,show m+1-m = 1 by omega,one_mul,Nat.mul_succ]
  congr 2; omega

def finish (t n k m : ℕ) :=
  let a := Flat.prev t (n+m*k)
  [Node.mk a a (fun _ _ => false)] ++ chain t n k m

theorem finish_succ (t n k m : ℕ) :
    finish t n k (m+1) = finish t (n+k) k m ++
      [⟨t+n+k-1,t+(n+k)+m*(k+1),(· || ·)⟩] := by
  simp only [finish,chain_succ,Nat.succ_mul,List.append_assoc]
  rw [show n+(m*k+k) = n+k+m*k by omega]

end FccHP.Net
