module

public import CubicHP.StackMoveTable

/-! One squaring of the zig-zag product by two reads from the preceding level. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Expander

open Mix Amplify
variable {U R B : Type} {k : U → R} {x : U → Tape}
    {n : U → ℕ} {D : ℕ} {G : ∀ u, Moves (Fin (n u)) B}
variable {A : Type} (H : Moves B A) (digits : B ≃ Fin D) (pack : B ≃ (A × A) × (A × A))
  {j : U → ℕ}

theorem higher (t : Stored k x ⟨D,digits⟩ (fun u => tower H digits pack (j u)))
    {p : ∀ u, Fin (D^(j u+1))}
    (i : Count k x (fun u => (p u).val)) (a : B) :
    Count k x (fun u => (tower H digits pack (j u+1) a (p u)).val) := by
  let v := fun u => (grow digits (j u)).symm (p u)
  let b : Numbering B := ⟨D,digits⟩
  let q := fun u => (finCongr (Nat.pow_succ D (j u)).symm).symm (p u)
  obtain ⟨r,w⟩ := Count.split_fixed b (n := fun u => D^j u) (i := q) i
  have lo : Count k x (fun u => (v u).1.val) := r
  have hi : Selects k x (fun u => (v u).2) := w
  let z := pack a
  let c := fun u => H z.1.1 (v u).2
  let y := fun u => H z.2.1 (H z.1.2 (c u))
  let a₁ := fun u => tower H digits pack (j u) (c u) (v u).1
  let a₂ := fun u => tower H digits pack (j u) (y u) (a₁ u)
  have r₁ : Count k x (fun u => (a₁ u).val) :=
    hi (fun u l => unary (tower H digits pack (j u) (H z.1.1 l) (v u).1).val)
      (fun l => t.get (p := fun u => (v u).1) lo _)
  have r₂ : Count k x (fun u => (a₂ u).val) :=
    hi (fun u l => unary (tower H digits pack (j u)
      (H z.2.1 (H z.1.2 (H z.1.1 l))) (a₁ u)).val)
      (fun l => t.get (p := a₁) r₁ _)
  have d := hi.value (fun l => (digits (H z.2.2 (H z.2.1 (H z.1.2 (H z.1.1 l))))).val)
  exact d.add ((Count.const k x D).mul r₂)

theorem grow_table (pos : 0 < D)
    (t : Stored k x ⟨D,digits⟩ (fun u => tower H digits pack (j u))) :
    Stored k x ⟨D,digits⟩ (fun u => tower H digits pack (j u+1)) := by
  have n := t.count pos
  apply Stored.build _ ((n.mul (.const _ _ D)).congr fun _ => (Nat.pow_succ ..).symm)
  intro V f z p src i
  exact higher H digits pack (j := fun v => j (f v)) (p := p)
    (src.trans (Fast.pull t f)) i

end CubicHP.Machine.Stack.Expander
