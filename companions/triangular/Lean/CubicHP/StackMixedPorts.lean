module

public import CubicHP.StackUndirected

/-! Interleave the normalized constraints with the independent always-accepting expander moves. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Sockets

open Amplify Normalize Mix PortWalk
variable {U R A B I : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}
  {S : ∀ u, System (Fin (n u)) A B} {M : ∀ u, Moves (Fin (n u)) I}

theorem mix (h : Walks.Ports k x (fun u => Numbering.fin (n u)) S)
    (go : ∀ (q : ∀ u, Fin (n u)), Count k x (fun u => (q u).val) →
      ∀ i j : I, Count k x (fun u => ((M u j).symm (M u i (q u))).val)) :
    Walks.Ports k x (fun u => Numbering.fin (n u)) (fun u => mixed (S u) (M u)) := by
  constructor
  · rintro r t ⟨dir,a,i,j⟩
    cases dir
    · exact go r t i j
    · exact h.next r t a
  · rintro r t ⟨dir,a,i,j⟩
    cases dir
    · exact Selects.const k x (false,a,j,i)
    · exact (h.incoming r t a).map (fun z => (true,z,i,j))
  · rintro r t ⟨dir,a,i,j⟩
    cases dir
    · exact Selects.const k x (fun _ => (1 : LongCode.Bit))
    · exact h.rel r t a

variable {p : U → Problem}

theorem normalized (h : Supplies k x p) :
    Walks.Ports k x (fun u => Numbering.fin (width degree (p u)))
      (fun u => normal graphs (by decide +kernel) (p u)) := by
  have b := Rounds.padded h (D := degree) (by decide +kernel)
  have base := directions (p := p) (n := fun u => width degree (p u))
    (fun u => Nat.le_pow_clog (by decide +kernel) _) h b
  apply mix (M := fun u => graphs (Nat.clog degree (p u).rows)) base
  intro r t i j
  have a := Expander.graphs_at h.rows (fun u => (p u).pos) (p := r) t i
  exact Expander.graphs_back h.rows (fun u => (p u).pos)
    (p := fun u => graphs (Nat.clog degree (p u).rows) i (r u)) a j

end CubicHP.Machine.Stack.Sockets
