module

public import SquareHP.SquareMaps
public import CubicHP.StackUnionBridge

/-! Interface to the verified weighted graph generator. Graph
    programs can emit a word and return a mask of edge triangles.
    Both identities also hold for a zero-size graph. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.BinarySource CubicHP.Ratios
open CubicHP.Threshold

def graphWord (d : Graphs.Data) : Word :=
  if p : 0 < d.n then Bridge.target d.edges p else []

def graphRead (d : Graphs.Data) (y : Candidate) : Option (Finset (CubicHP.EdgeTriple d.n)) :=
  if p : 0 < d.n then
    (decode (Bridge.target d.edges p) y).map (Bridge.read d.edges p)
  else none

def emit (z : Factor × Graphs.Data) := binary (bits (graphWord z.2))
def response (z : Factor × Graphs.Data × Candidate) :=
  optionBits Graphs.triangles (graphRead z.2.1 z.2.2)

structure Programs : Prop where
  word : Fast Prod.fst (given Graphs.encode) emit
  mask : Fast Prod.fst (given Coded.query) response

variable {J : ℕ} {s : Fin J → ℕ} (r : ℕ)
  (D : Instance Candidate) (G : ∀ i, CubicHP.Graph (s i))
  (recover : ∀ i, Finset (CubicHP.EdgeTriple (s i)) → Candidate)

theorem projection {p : Prop} [Decidable p] (w : p → Word)
    (a : ∀ h, Fold (w h) → Candidate) (d : Candidate) :
    (if h : p then w h else []) =
      (if h : p then (⟨w h,a h⟩ : Bridge.Procedure Candidate) else ⟨[],fun _ => d⟩).word := by
  split <;> rfl

theorem word_eq : graphWord (Unions.graph r G) = (Bridge.batchAt D G recover r).word :=
  projection (Bridge.target (combine r G).union) (Bridge.convert D G recover) D.seed

theorem selection {α : Type} (D : Instance Candidate) (w : Word)
    (read : Fold w → α) (use : α → List Candidate) (y : Candidate) :
    D.select (optionList use ((decode w y).map read)) =
      solve ⟨w,fun f => D.select (use (read f))⟩ D.seed y := by
  simp only [solve]
  cases decode w y <;> rfl

def results (y : Candidate) :=
  optionList (Unions.collect r G recover) (graphRead (Unions.graph r G) y)

theorem choice_eq (y : Candidate) :
    D.select (results r G recover y) = solve (Bridge.batchAt D G recover r) D.seed y := by
  unfold results graphRead Unions.graph Bridge.batchAt
  dsimp only
  split
  next p =>
    exact selection D (Bridge.batch G p) (Bridge.read (combine r G).union p)
      (Unions.collect r G recover) y
  simp only [solve]
  cases decode [] y <;> rfl

end SquareHP.Binary.IO
