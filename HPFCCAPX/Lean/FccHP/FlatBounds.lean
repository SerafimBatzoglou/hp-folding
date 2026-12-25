module

public import FccHP.FlatFields

/-! Every produced reference is already available at that gate. The binary columns have a quadratic size bound. -/
@[expose] public section
namespace FccHP.Flat
open Source Verifier Protect Layout NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

def valid (t : ℕ) (l : List Node) :=
  ∀ i : Fin l.length, (l.get i).left < t+i.val ∧ (l.get i).right < t+i.val

theorem old {i : Fin n} {w : Wire t n} (h : earlier i w) : rank w < t + i.val := by
  cases w with
  | inl j =>
    change j.val < _
    omega
  | inr j =>
    change j.val < i.val at h
    change t+j.val < _
    omega

theorem view_ok (b : Bank t) : valid t (view b) := by
  intro i
  let j : Fin b.n := i.cast (view_length b)
  have e : (view b).get i = entries b.circuit j := by
    rw [List.get_eq_getElem]
    simp [view,j]
    rfl
  rw [e]
  exact ⟨old (b.circuit.left_lt j),old (b.circuit.right_lt j)⟩

theorem bound (b : Bank t) :
    (data (view b)).length ≤ b.n*(t+b.n) + (b.n*(t+b.n) + b.n*4) := by
  have p := Format.length_rows (Format.wire t b.n) (t+b.n) Format.length_wire b.n
  have q := Format.length_rows Format.truth 4 (fun o => (Format.length_truth o).le)
    b.n b.circuit.op
  simp only [rows] at p q
  rw [data,List.append_assoc,List.length_append,List.length_append]
  simp only [view,List.flatMap_def,List.map_ofFn]
  exact Nat.add_le_add (p b.circuit.left) (Nat.add_le_add (p b.circuit.right) q)

end FccHP.Flat
