module

public import FccHP.ThreeRoles

/-! Join the six tests, then all bits of a packet. The proof
does not impose any restriction on the bits carried by a triangle. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits : ℕ} {pos : 0 < bits}
  {p d s t n e : ℕ} {u v a b c z : ℤ} {xs ys : List (Tag (period bits))}

theorem trio_bit (pos : 0 < bits) (u v : ℤ) (p s : ℕ) (A B C : Bool) :
    Trio pos u v (origin bits p+s) (origin bits p+(s+108))
      (bitWord pos s (abRole A B)) (bitWord pos s (acRole A C))
      (bitWord pos s (bcRole B C)) := by
  have a := test_trio pos u v p s A B C (.A false)
  have b := a.join (test_trio pos u v p (s+18) A B C (.A true))
  have c := b.join (test_trio pos u v p (s+36) A B C (.B false))
  have d := c.join (test_trio pos u v p (s+54) A B C (.B true))
  have e := d.join (test_trio pos u v p (s+72) A B C (.C false))
  exact e.join (test_trio pos u v p (s+90) A B C (.C true))

theorem trio_list (hn : 0 < n) (width : ℕ)
    (X Y Z : Fin n → List (Tag (period bits)))
    (each : ∀ i, Trio pos u v (s+width*i.val) (s+width*i.val+width) (X i) (Y i) (Z i)) :
    Trio pos u v s (s+width*n) (stream X) (stream Y) (stream Z) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    simp only [stream,List.ofFn_succ,List.flatten_cons]
    have a : Trio pos u v s (s+width) (X 0) (Y 0) (Z 0) := by simpa using each 0
    by_cases nz : n = 0
    · subst n; simpa using a
    have r := ih (s := s+width) (by omega)
      (fun i => X i.succ) (fun i => Y i.succ) (fun i => Z i.succ) (by
        intro i
        have h := each i.succ
        rw [Fin.val_succ,Nat.mul_succ,show s+(width*i.val+width) = s+width+width*i.val by omega] at h
        exact h)
    rw [Nat.mul_succ,show s+(width*n+width) = s+width+width*n by omega]
    exact a.join r

theorem trio_packet (pos : 0 < bits) (u v : ℤ) (p : ℕ) (A B C : Bits bits) :
    Trio pos u v (origin bits p) (origin bits p+108*bits)
      (packet pos (fun i => abRole (A i) (B i)))
      (packet pos (fun i => acRole (A i) (C i)))
      (packet pos (fun i => bcRole (B i) (C i))) := by
  exact trio_list (s := origin bits p) pos 108
    (fun i => bitWord pos (108*i.val) (abRole (A i) (B i)))
    (fun i => bitWord pos (108*i.val) (acRole (A i) (C i)))
    (fun i => bitWord pos (108*i.val) (bcRole (B i) (C i)))
    (fun i => by rw [Nat.add_assoc]; exact trio_bit pos u v p _ _ _ _)

end FccHP.Stack
