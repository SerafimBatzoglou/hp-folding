module
public import Ratio.GapsTime
public import Ratio.StackTable

/-! Finite states have a constant space bound independent of the input.
Tables can be indexed by any computed label. -/
@[expose] public section
namespace Ratio

instance : Fintype Flag where
  elems := {.zero,.short,.long}
  complete := by intro k; cases k <;> simp

namespace Cost
open Machine.Stack Polynomial
variable {U V A B C : Type} {x y : U → Bits} {z : V → Bits}
  {n : U → ℕ} [Fintype A] [Fintype B] [Fintype C]

def Named (x : U → Bits) (a : U → A) := Writes x (fun u => label (a u))

namespace Named
variable {a : U → A} {b : U → B}

theorem fixed (x : U → Bits) (a : A) : Named x (fun _ => a) := Writes.fixed _ _

theorem via (h : Named x a) (g : V → U) (s : Writes z (fun v => x (g v))) :
    Named z (fun v => a (g v)) := s.trans (Fast.pull h g)

theorem congr (h : Named x a) {b : U → A} (e : ∀ u, a u = b u) : Named x b :=
  funext e ▸ h

theorem cases (h : Named x a) (piece : ∀ t : A, Writes
    (fun u : {v // a v = t} => x u.val) (fun u => y u.val)) : Writes x y :=
  Fast.casesOf label_inj h piece

theorem emit (h : Named x a) (f : A → Bits) : Writes x (fun u => f (a u)) := by
  apply h.cases
  intro t
  exact (Writes.fixed _ (f t)).congr fun u => by rw [u.property]

theorem map (h : Named x a) (f : A → B) : Named x (fun u => f (a u)) :=
  h.emit fun t => label (f t)

theorem map₂ (h : Named x a) (g : Named x b) (f : A → B → C) :
    Named x (fun u => f (a u) (b u)) := by
  apply h.cases
  intro t
  have v := g.via (Subtype.val (p := fun u => a u = t)) (Writes.input _)
  exact (v.map (f t)).congr fun u => by dsimp; rw [u.property]

theorem test (h : Named x a) (f : A → Prop) : Test x (fun u => f (a u)) := by
  classical
  exact ⟨_, h.emit (fun t => [decide (f t)]), fun _ => decide_eq_true_iff⟩

theorem iterate {state : U → ℕ → A} (steps : Num x n)
    (start : Named x (fun u => state u 0))
    (advance : ∀ {V : Type} (g : V → U) {z : V → Bits} {j : V → ℕ},
      Writes z (fun v => x (g v)) → Num z j → Named z (fun v => state (g v) (j v)) →
        Named z (fun v => state (g v) (j v + 1))) :
    Named x (fun u => state u (n u)) := by
  let data := fun u i => label (state u i)
  apply Fast.fold (a := data) steps start
  · intro _
    exact ⟨C (Fintype.card A),fun _ _ _ _ => by rw [eval_C]; exact label_size _⟩
  · exact advance Sigma.fst (Advance.source (fun _ => ()) x n data)
      (Advance.index (fun _ => ()) x n data) (Advance.state (fun _ => ()) x n data)

end Named

theorem Test.select {a b : U → A} {p : U → Prop} [∀ u, Decidable (p u)]
    (h : Test x p) (left : Named x a) (right : Named x b) :
    Named x (fun u => if p u then a u else b u) := by
  apply Fast.congr (h.branch left right)
  intro u
  dsimp only
  split <;> rfl

theorem Num.flag (nT : Num x n) : Named x (fun u => Ratio.flag (n u)) := by
  apply (((nT.eq (.lit _ 0)).select (.fixed _ Flag.zero)
    ((nT.eq (.lit _ 1)).select (.fixed _ Flag.short) (.fixed _ Flag.long)))).congr
  intro u
  match n u with
  | 0 => rfl
  | 1 => rfl
  | m+2 => simp [Ratio.flag]

end Cost
end Ratio
