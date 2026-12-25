module

public import FccHP.FlatProgram

/-! A bit-for-bit replacement for the finite reduction, with an explicit acyclic table of polynomially many gates. -/
@[expose] public section
namespace FccHP.Flat
open Source Verifier Protect Layout NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

variable {P : Source.Problem} (A : Algorithm P)

noncomputable def pack (u : Data) :=
  generate A.index u (A.cap u) (limit u (A.cap u)) (time A u) P.mode (A.solve u)

noncomputable def nodes (u : Data) :=
  schedule A.index u (A.cap u) (limit u (A.cap u)) (time A u)

theorem ordered (u : Data) :
    valid (A.cap u+1) (nodes A u) ∧ (nodes A u).length = (gatePoly A).eval u.length ∧
    (data (nodes A u)).length ≤ (A.input u).n*((A.input u).t+(A.input u).n) +
      ((A.input u).n*((A.input u).t+(A.input u).n)+(A.input u).n*4) := by
  have e : nodes A u = view (A.bus u).bank := (exact_schedule _ _ _ _ _ le_rfl).symm
  rw [e]
  exact ⟨view_ok _,(view_length _).trans (dimensions A u).2.1,bound _⟩

theorem program (u : Data) {R : ℚ} (v : 1 < R) :
    (pack A u).length ≤ A.description.eval u.length ∧
    A.instanceMap v u = Format.instanceMap A.lower v (pack A u) ∧
    (P.valid u → ∀ a, A.solutionMap v u a =
      Stream.unpad (Format.solutionMap A.lower v (pack A u) a)) := by
  rw [pack,← Flat.exact A u]
  exact ⟨A.description_le u,rfl,fun h a => (Stream.final_pass A v h a).symm⟩

end FccHP.Flat
