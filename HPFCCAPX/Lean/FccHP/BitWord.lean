module

public import FccHP.Roles

/-! Six consecutive tests per bit, followed by the next bit
at the prescribed chronological offset. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {d s r e : ℕ} {xs ys : List (Tag (period bits))}

def bitWord (pos : 0 < bits) (s : ℕ) (act : Test → Role) :=
  testWord pos s (act (.A false)) ++ testWord pos (s+18) (act (.A true)) ++
  testWord pos (s+36) (act (.B false)) ++ testWord pos (s+54) (act (.B true)) ++
  testWord pos (s+72) (act (.C false)) ++ testWord pos (s+90) (act (.C true))

theorem bit_span (act : Test → Role) (start : s%3 = 0) :
    Span pos 0 s (s+108) (bitWord pos s act) := by
  have p := test_span (pos := pos) (act (.A false)) start
  have q := p.append (test_span (act (.A true)) (by omega))
  have r := q.append (test_span (act (.B false)) (by omega))
  have t := r.append (test_span (act (.B true)) (by omega))
  have u := t.append (test_span (act (.C false)) (by omega))
  exact u.append (test_span (act (.C true)) (by omega))

theorem span_bits {n : ℕ} (hn : 0 < n) (x : Fin n → List (Tag (period bits)))
    (each : ∀ i, Span pos 0 (s+108*i.val) (s+108*i.val+108) (x i)) :
    Span pos 0 s (s+108*n) (List.ofFn x).flatten := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    have start : Span pos 0 s (s+108) (x 0) := by simpa using each 0
    by_cases e : n = 0
    · subst n
      simpa using start
    have rest := ih (s := s+108) (by omega) (fun i => x i.succ) (by
      intro i
      have p := each i.succ
      rw [show s+108*i.succ.val = s+108+108*i.val by rw [Fin.val_succ]; omega] at p
      exact p)
    rw [show s+108*(n+1) = s+108+108*n by omega]
    exact start.append rest

abbrev Actions (bits : ℕ) := Fin bits → Test → Role

def packet (pos : 0 < bits) (act : Actions bits) : List (Tag (period bits)) :=
  (List.ofFn (fun i : Fin bits => bitWord pos (108*i.val) (act i))).flatten

theorem packet_span (act : Actions bits) :
    Span pos 0 0 (108*bits) (packet pos act) := by
  have result := span_bits (s := 0) (pos := pos) pos
    (fun i => bitWord pos (108*i.val) (act i)) (by
      intro i
      rw [Nat.zero_add]
      exact bit_span _ (by omega))
  rw [Nat.zero_add] at result
  exact result

end FccHP.Seven
