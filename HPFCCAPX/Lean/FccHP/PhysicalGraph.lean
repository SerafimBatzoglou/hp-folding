module

public import FccHP.PhysicalDecode

/-! Apply the physical machine to the generated repeated graph and exact variable-height field code. -/
@[expose] public section
namespace FccHP.Physical
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Seven Alphabet ProbeCost
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Coding
variable {G : ∀ s, Tripartite (Fin (n s)) (g s)} {x : S → ℕ → Site}
variable {r : ℕ}

def decoded (big : Large r) (G : Tripartite (Fin N) M) (x : ℕ → Site) :=
  G.decode (Tape.encode big N) big.bits_pos x

theorem numbered (big : Large r) (a : TorusCost.Plan src G) (z : Path src x) :
    Packing src (fun s => decoded big (G s) (x s)) := by
  refine decode (code := fun s => Tape.encode big (n s)) big.bits_pos a
    (HeightCost.shape big a.names).2.2 ?_ z
  intro X w l q i b j d
  exact PolyCost.access big (reindex a.names l q) i b j d

def levelSize (K u : ℕ) := Verifier.scale K (Compare.target 16) u

def result (R : ℚ) (K u : ℕ) (z : Input) (x : ℕ → Site) :=
  let L := Compare.target 16
  let G := RepeatCost.prepared R K L u z
  decoded (Graded.parameter_ok K (Test.target (2*4) (32*L)) u).1 G x

theorem actual (v : 1 < R) (K u : ℕ) {z : S → Input}
    (a : Output src (fun s => (z s).pack)) (b : Path src x) :
    Packing src (fun s => result R K u (z s) (x s)) :=
  numbered (Graded.parameter_ok K (Test.target (2*4) (32*Compare.target 16)) u).1
    (RepeatCost.fromInput (p := z) a v K (levelSize K u) (Compare.target_positive 16)) b
end FccHP.Physical
