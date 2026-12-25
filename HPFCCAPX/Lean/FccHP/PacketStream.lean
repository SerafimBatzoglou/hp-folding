module

public import FccHP.BitWord

/-! A stream of complete packets has a legal wrap at each join.
This proof allows an empty stream and both marker parities. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {d s r e : ℕ} {xs ys : List (Tag (period bits))}

variable {p : ℕ}

def Cycle (pos : 0 < bits) (d : ℕ) (xs : List (Tag (period bits))) :=
  (seven bits pos).Block (clock bits pos d 0) (clock bits pos d (108*bits-1)) xs

theorem Cycle.append (left : Cycle pos d xs) (right : Cycle pos d ys) :
    Cycle pos d (xs++ys) := by
  have edge := clock_join (pos := pos) d (108*bits-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 108*bits),clock_wrap] at edge
  exact Alphabet.Block.append left right edge

def stream (x : Fin p → List (Tag (period bits))) := (List.ofFn x).flatten

theorem cycle_stream (nonempty : 0 < p) (x : Fin p → List (Tag (period bits)))
    (h : ∀ i, Cycle pos d (x i)) : Cycle pos d (stream x) := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [stream,List.ofFn_succ,List.flatten_cons]
    by_cases b : p = 0
    · subst p; simpa using h 0
    · exact (h 0).append (ih (by omega) (fun i => x i.succ) (fun i => h _))

theorem stream_legal (x : Fin p → List (Tag (period bits)))
    (h : ∀ i, Span pos d 0 (108*bits) (x i)) : (seven bits pos).Legal (stream x) := by
  by_cases nonempty : 0 < p
  · exact (cycle_stream (d := d) nonempty x (fun i => (h i).block)).path
  · have e : p = 0 := by omega
    subst p
    exact List.IsChain.nil

theorem stream_size (x : Fin p → List (Tag (period bits)))
    (h : ∀ i, Span pos d 0 (108*bits) (x i)) : (stream x).length ≤ limit bits p := by
  have rough : (stream x).length ≤ p*(3*(108*bits)) := by
    induction p with
    | zero => simp [stream]
    | succ p ih =>
      rw [stream,List.ofFn_succ,List.flatten_cons,List.length_append,Nat.succ_mul p]
      have tail := ih (fun i => x i.succ) (fun i => h _)
      have first := (h 0).size
      unfold stream at tail
      omega
  have eq : 3*(period bits*p) = 2*(p*(3*(108*bits))) := by
    rw [period,show 216 = 2*108 by decide]
    ac_rfl
  rw [limit,eq,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact rough

def idle (pos : 0 < bits) := forward pos 1 0 (108*bits)

theorem idle_span : Span pos 1 0 (108*bits) (idle pos) := by
  have seq := forward_block (pos := pos) 1 0 (by omega : 0 < 108*bits)
  rw [Nat.zero_add] at seq
  exact ⟨by omega,seq,by simp only [idle,forward,List.length_map,List.length_range']; omega⟩

end FccHP.Seven
