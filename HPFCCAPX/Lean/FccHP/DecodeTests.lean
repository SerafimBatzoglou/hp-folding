module

public import FccHP.DecodeSpan

/-! Read the exact templates in their actual order of emission.
In particular single and triple spans have the same external ports. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {w : Word} {l m r s t o e a b c d i j : ℕ}
  {A B C : ℕ → Idx w} {x y : Idx w} {xs ys : List (Tag (period bits))}

theorem decode_test (a : Role) (top : s+18 ≤ 108*bits) :
    Decodes pos s (s+18) (testWord pos s a) := by
  cases a <;> rw [testWord]
  · have p := decode_excursion (pos := pos) (l := s) (r := s+3) (by omega) (by omega)
    have q := Decodes.append p (decode_single (r := s+9) (by omega) (by omega))
    have r := Decodes.append q (decode_excursion (r := s+12) (by omega) (by omega))
    have t := Decodes.append r (decode_excursion (r := s+15) (by omega) (by omega))
    exact Decodes.append t (decode_excursion (by omega) top)
  · have p := decode_excursion (pos := pos) (l := s) (r := s+12) (by omega) (by omega)
    exact Decodes.append p (decode_excursion (by omega) top)
  · have p := decode_single (pos := pos) (l := s) (r := s+3) (by omega) (by omega)
    have q := Decodes.append p (decode_excursion (r := s+6) (by omega) (by omega))
    have r := Decodes.append q (decode_excursion (r := s+9) (by omega) (by omega))
    exact Decodes.append r (decode_single (by omega) top)
  · exact decode_single (by omega) top

theorem decode_bit (act : Test → Role) (top : s+108 ≤ 108*bits) :
    Decodes pos s (s+108) (bitWord pos s act) := by
  have p := decode_test (pos := pos) (s := s) (act (.A false)) (by omega)
  have q := Decodes.append p (decode_test (act (.A true)) (by omega))
  have r := Decodes.append q (decode_test (act (.B false)) (by omega))
  have t := Decodes.append r (decode_test (act (.B true)) (by omega))
  have u := Decodes.append t (decode_test (act (.C false)) (by omega))
  exact Decodes.append u (decode_test (act (.C true)) top)

theorem decode_bits {n : ℕ} (hn : 0 < n) (x : Fin n → List (Tag (period bits)))
    (each : ∀ i, Decodes pos (s+108*i.val) (s+108*i.val+108) (x i)) :
    Decodes pos s (s+108*n) (List.ofFn x).flatten := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    have start : Decodes pos s (s+108) (x 0) := by simpa using each 0
    by_cases e : n = 0
    · subst n
      simpa using start
    have rest := ih (s := s+108) (by omega) (fun i => x i.succ) (by
      intro i
      have p := each i.succ
      rw [show s+108*i.succ.val = s+108+108*i.val by rw [Fin.val_succ]; omega] at p
      exact p)
    rw [show s+108*(n+1) = s+108+108*n by omega]
    exact Decodes.append start rest

theorem decode_packet (act : Actions bits) : Decodes pos 0 (108*bits) (packet pos act) := by
  have result : Decodes pos 0 (0+108*bits) (packet pos act) :=
    decode_bits (s := 0) pos (fun i => bitWord pos (108*i.val) (act i)) (by
      intro i
      rw [Nat.zero_add]
      exact decode_bit _ (by omega))
  rw [Nat.zero_add] at result
  exact result

end FccHP.Seven
