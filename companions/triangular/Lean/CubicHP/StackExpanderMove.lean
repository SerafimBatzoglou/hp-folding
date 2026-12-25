module

public import CubicHP.StackExpanderTable

/-! The exact fixed expander family in both directions for every covering power. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Expander

open Mix Amplify
variable {U R B : Type} {k : U → R} {x : U → Tape}
    {n : U → ℕ} {D : ℕ} {G : ∀ u, Moves (Fin (n u)) B}

theorem graphs_at {q : U → ℕ} (c : Count k x q) (pos : ∀ u, 0 < q u)
    {p : ∀ u, Fin (degree ^ Nat.clog degree (q u))}
    (i : Count k x (fun u => (p u).val)) (a : Fin degree) :
    Count k x (fun u => (graphs (Nat.clog degree (q u)) a (p u)).val) :=
  (covering (Mix.seed Mix.K 8) Mix.digits Mix.pack (by decide +kernel) c pos).get (p := p) i
    (Mix.digits.symm a)

theorem graphs_back {q : U → ℕ} (c : Count k x q) (pos : ∀ u, 0 < q u)
    {p : ∀ u, Fin (degree ^ Nat.clog degree (q u))}
    (i : Count k x (fun u => (p u).val)) (a : Fin degree) :
    Count k x (fun u => ((graphs (Nat.clog degree (q u)) a).symm (p u)).val) := by
  let n := fun u => degree ^ Nat.clog degree (q u)
  apply Count.locate (fun u => Numbering.fin (n u))
    (fun u => (graphs (Nat.clog degree (q u)) a).symm (p u))
    (c.cover (.const k x degree) (fun _ => by decide +kernel) pos)
  intro V f z j src idx
  have h := graphs_at (p := j) (Pins.count_from c src) (fun _ => pos _) idx a
  apply (h.eq (Pins.count_from i src)).congr
  intro v
  simp [Equiv.eq_symm_apply,Fin.ext_iff]

end CubicHP.Machine.Stack.Expander
