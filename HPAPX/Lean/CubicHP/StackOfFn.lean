module

public import CubicHP.StackTabulate

/-! Construct a table by ranging over a varying finite index set, and access its exact entries. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin
variable {U V R : Type} {k : U → R} {x : U → Tape}
  {n : U → ℕ} {y : (u : U) → Fin (n u) → Tape}

theorem Table.ofFn (c : Count k x n)
    (h : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, Fin (n (f w))),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => (j w).val) →
      Fast (fun w => k (f w)) z (fun w => y (f w) (j w))) :
    Table k x (fun u => List.ofFn (y u)) := by
  refine Reads.tabulate ?_ (c.congr fun _ => List.length_ofFn.symm)
  let l := fun u => List.ofFn (y u)
  let j := fun v : Point l => (⟨v.2.val,by simpa only [l,List.length_ofFn] using v.2.isLt⟩ :
    Fin (n v.1))
  have r := Fast.refl (fun v : Point l => k v.1)
    (fun v => pairBits (x v.1) (unary v.2.val))
  apply (h _ Sigma.fst _ j r.first r.second).congr
  intro v
  simp [j]

theorem Table.get (h : Table k x (fun u => List.ofFn (y u)))
    (j : ∀ u, Fin (n u)) (b : Count k x (fun u => (j u).val)) :
    Fast k x (fun u => y u (j u)) := by
  apply (h.read b).congr
  intro u
  simp

theorem Table.trans {z : U → Tape} {l : U → List Tape}
    (a : Fast k x z) (b : Table k z l) : Table k x l := Fast.trans a b

theorem Table.ofFn_len (h : Table k x (fun u => List.ofFn (y u))) :
    Count k x n := h.len.congr fun _ => List.length_ofFn

end CubicHP.Machine.Stack
