module

public import CubicHP.StackGameCompile

/-! Read exactly the vertex segment and apply the specified nearest-point decoder with its original tie rule. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Games

open Amplify LongCode
variable {U R B : Type} {k : U → R} {x : U → Tape}
  {V I : U → Type} {v : ∀ u, Numbering (V u)} {i : ∀ u, Numbering (I u)}
  {G : ∀ u, Game (V u) (I u) B} {e : ∀ u, I u}

theorem bit_at {m : U → ℕ} {y : ∀ u, Clause.Assignment (m u)} {j : ∀ u, Fin (m u)}
    (t : Fast k x (fun u => binary (List.ofFn (y u))))
    (a : Count k x (fun u => (j u).val)) : Selects k x (fun u => y u (j u)) := by
  have bit : Fast k x (fun u => [finTwoEquiv (y u (j u))]) := by
    apply ((t.discard a).inspect (fun o => o.getD false)).congr
    intro u
    simp [binary,List.head?_drop]
  simpa only [Equiv.symm_apply_apply] using (Selects.bit bit).map finTwoEquiv.symm

variable (b : Numbering B) [Fintype B] [DecidableEq B] [Inhabited B]

omit [DecidableEq B] [Inhabited B] in
theorem vertex {a : ∀ u, V u} {y : ∀ u, Game.Data (v u) (i u) b}
    (j : Count k x (atIndex v a)) (t : Fast k x (fun u => binary (List.ofFn (y u)))) :
    Selects k x (fun u => Game.vertex (v u) (i u) b (y u) (a u)) := by
  apply Selects.assemble
  intro p
  have g := bit_at (y := y) (j := fun u => (Game.cells (v u) (i u) b).idx (.inl (a u,p)))
    t (left i b j p)
  exact g.map Numbering.bit.idx.symm

theorem back [∀ u, Nonempty (I u)]
    {a : ∀ u, V u} (n : Count k x (fun u => (v u).n)) (m : Count k x (fun u => (i u).n))
    (y : ∀ u, ((G u).compile (v u) (i u) b).State)
    (t : Fast k x (fun u => binary (List.ofFn (y u)))) (j : Count k x (atIndex v a)) :
    Selects k x (fun u => (G u).back (v u) (i u) b (y u) (a u)) := by
  have c := cell_count (v := v) (i := i) b n m
  have p := Literals.projection (l := fun u => (Game.rows (i u) b).n) (d := 10)
    (y := y) c t
  exact (vertex (v := v) (i := i) b j p).map (LongCode.decode b.order)

end CubicHP.Machine.Stack.Games
