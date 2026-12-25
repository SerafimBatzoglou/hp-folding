module

public import CubicHP.StackExpanderMove

/-! Project the actual expander permutation onto arbitrary occurrence counts and preserve incoming ports. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Expander

open Mix Amplify
variable {U R B : Type} {k : U → R} {x : U → Tape}
    {n : U → ℕ} {D : ℕ} {G : ∀ u, Moves (Fin (n u)) B}

open Expansion

theorem padded_at {q : U → ℕ} (c : Count k x q) (pos : ∀ u, 0 < q u)
    {p : ∀ u, Fin (degree * q u)} (i : Count k x (fun u => (p u).val)) (a : Fin degree) :
    Count k x (fun u => (padded (upper (by decide +kernel : 1 < degree) (pos u))
      (graphs (Nat.clog degree (q u)) a) (p u)).val) := by
  let n := fun u => degree ^ Nat.clog degree (q u)
  have m : Count k x n := c.cover (.const _ _ degree) (fun _ => by decide +kernel) pos
  apply Fast.branch (Pins.less i m)
  · let V := {u : U // decide ((p u).val < n u) = true}
    have lt (v : V) : (p v.val).val < n v.val := of_decide_eq_true v.property
    have h := graphs_at (c.pull (Subtype.val : V → U)) (fun v => pos v.val)
      (p := fun v => ⟨(p v.val).val,lt v⟩) (i.pull Subtype.val) a
    apply h.congr
    intro v
    dsimp only [Mix.padded]
    rw [dite_eq_left (lt v)]
    rfl
  · apply (Fast.pull i Subtype.val).congr
    intro v
    dsimp only [Mix.padded]
    rw [dite_eq_right (of_decide_eq_false v.property)]

-- Keep the degree a variable during reductions of the port equivalence.
private theorem route_for {d : ℕ} (base : 1 < d) (P : Powers d)
    (step : ∀ {q : U → ℕ}, Count k x q → ∀ (pos : ∀ u, 0 < q u)
      {p : ∀ u, Fin (d * q u)}, Count k x (fun u => (p u).val) → ∀ a : Fin d,
      Count k x (fun u => (padded (upper base (pos u))
        (P (Nat.clog d (q u)) a) (p u)).val))
    {q : U → ℕ} (c : Count k x q)
    {p : ∀ u, Fin (q u)} (i : Count k x (fun u => (p u).val)) (a : Fin (d*d)) :
    let z := fun u => routing P base (q u) (p u,a)
    Count k x (fun u => (z u).1.val) ∧ Selects k x (fun u => (z u).2) := by
  let t := finProdFinEquiv.symm a
  have pos := fun u => (p u).pos
  let y := fun u => finProdFinEquiv (t.1,p u)
  have f : Count k x (fun u => (y u).val) := i.add (c.mul (.const k x t.1.val))
  have b := step c pos (p := y) f t.2
  let w := fun u => padded (upper base (pos u))
    (P (Nat.clog d (q u)) t.2) (y u)
  obtain ⟨l,r⟩ := Count.split_pair (n := fun _ => d) (m := q) (i := w) b c
  have s := Selects.of_count (Numbering.fin d)
    (a := fun u => (finProdFinEquiv.symm (w u)).1) l
  simp only [routing,pos,↓reduceDIte]
  exact ⟨r,s.map (fun v => finProdFinEquiv (v,t.2))⟩

theorem route {q : U → ℕ} (c : Count k x q)
    {p : ∀ u, Fin (q u)} (i : Count k x (fun u => (p u).val)) (a : Fin (degree*degree)) :
    let z := fun u => routing graphs (by decide +kernel) (q u) (p u,a)
    Count k x (fun u => (z u).1.val) ∧ Selects k x (fun u => (z u).2) :=
  route_for (k := k) (x := x) (by decide +kernel) graphs
    (fun {q} h pos {j} i a => padded_at (q := q) h pos (p := j) i a) c (p := p) i a

end CubicHP.Machine.Stack.Expander
