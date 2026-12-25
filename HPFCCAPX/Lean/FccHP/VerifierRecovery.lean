module

public import FccHP.VerifierFamily
public import FccHP.MaterializeTable

/-! Unpack the actual one-word construction and decoder into a circuit-level statement. -/
@[expose] public section
namespace FccHP.Verifier
open Iterate Protect
variable {V I X Y : Type} {n t N : ℕ}

variable {k L u : ℕ} {lengths gates : Fin k → ℕ}
  (C : ∀ i, Circuit (lengths i) (gates i))

open Test.Symbols Coding Graded Seven Tripartite

def assemble (L u : ℕ) (B : ∀ i, Iterate.System (length (lengths i))) : Word × ((ℕ → Site) → ∀ i, Option (Protect.Bits (lengths i))) :=
  let E := fun i => (B i).codec
  let A := fun i => (B i).checks
  let p := fun i => (B i).inputs
  let G := repeated (scale k L u) (Torus.graphs (Clause.schemes (Test.expanded (systems E A))))
  let bits := (parameter_ok k (Test.target (2*4) (32*L)) u).1.bits_pos
  let code := Tape.encode (parameter_ok k (Test.target (2*4) (32*L)) u).1
    (population (scale k L u) (Test.sizesAt (fun i => (B i).tests) (2*4))
      (Test.namesAt (fun i => (B i).tests) (2*4)))
  let w := (G.family code).word bits
  let read := fun points => Protect.candidates E A p (fun i => (C i).accept)
    (scale k L u) (G.decode code bits points)
  (w,read)

def compile (L u : ℕ) : Word × ((ℕ → Site) → ∀ i, Option (Protect.Bits (lengths i))) :=
  assemble C L u (fun i => Materialize.amplify (C i).source L)

theorem compile_eq (L u : ℕ) :
    compile C L u = assemble C L u (fun i => (C i).tests L) := by
  simp only [compile,Materialize.amplify_eq,Circuit.tests]

theorem verified (h : 0 < k) (pos : ∀ i, 0 < lengths i)
    (big : Compare.target 16 ≤ L) (u : ℕ) :
    let w := (compile C L u).1
    let decode := (compile C L u).2
    w.length ≤ bound lengths gates L u ∧
    ∀ f : Fold w,
      (∀ i x, decode f.coord i = some x → (C i).accept x = true) ∧
      ∀ a b, Approx f a b → 2^(scale k L u)*a ≤ 2*b →
        ∀ i, (∀ j ≤ i, Yes (C j).accept) →
          ∃ x, decode f.coord i = some x ∧ (C i).accept x = true := by
  rw [compile_eq]
  obtain ⟨sz,dec⟩ := output C h pos big u
  exact ⟨sz.trans (word_cost C pos ((Compare.target_positive _).trans_le big) u),dec⟩

theorem recovery (h : 0 < k) (pos : ∀ i, 0 < lengths i)
    (big : Compare.target 16 ≤ L) (u : ℕ) :
    Recovery C (scale k L u) (bound lengths gates L u) :=
  ⟨(compile C L u).1,(compile C L u).2,verified C h pos big u⟩

theorem circuit_word (h : 0 < k) (pos : ∀ i, 0 < lengths i) (u : ℕ) :
    Recovery C (scale k (Compare.target 16) u) (bound lengths gates (Compare.target 16) u) :=
  recovery C h pos le_rfl u
end FccHP.Verifier
