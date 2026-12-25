module

public import CubicHP.StackOptionalTable

/-! The two binary graph programs still needed and their exact interface with the candidate list. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Coded

open Ratios BinarySource NPComplete.CookLevin Amplify Threshold

def steps (B : ℕ) (r : Factor) := tests B (precision B r)
def labels (B : ℕ) (r : Factor) := Tower.labels (Q threshold) (steps B r)

def word (B : ℕ) (r : Factor) (d : Graphs.Data) := d.edges.codedWord (labels B r)

def extract (B : ℕ) (r : Factor) (d : Graphs.Data) (y : Candidate) :=
  (Direction.decode (word B r d) y).map
    (d.edges.decodeWord (labels B r) (Threshold.ready (Q threshold) 36 (steps B r)).big)

def output (B : ℕ) (z : Factor × Graphs.Data) := binary (Direction.bits (word B z.1 z.2))
def query (p : Graphs.Data × Candidate) := pairBits (Graphs.encode p.1) (binary p.2)
def response (B : ℕ) (z : Factor × Graphs.Data × Candidate) :=
  optionBits Graphs.triangles (extract B z.1 z.2.1 z.2.2)

structure Programs (B : ℕ) : Prop where
  emit : Fast Prod.fst (given Graphs.encode) (output B)
  recover : Fast Prod.fst (given query) (response B)

theorem agreement {J n : ℕ} (p : Fin J → Circuit (bits n))
    (y : Candidate) :
    let b := parameter (Q threshold) 36 J
    let G := parts Normalize.amplifier p
    let g := Unions.graph b G
    let γ := Tower.labels (Q threshold) J
    let read := (Direction.decode (g.edges.codedWord γ) y).map
      (g.edges.decodeWord γ (Threshold.ready (Q threshold) 36 J).big)
    optionList (fun q => (Unions.collect b G (retrieve Normalize.amplifier p) q).map binary) read =
      (listFor p y).map binary := by
  intro b G g γ read
  have e : read = (Direction.decode (CircuitTransfer.target p) y).map
      (g.edges.decodeWord γ (Threshold.ready (Q threshold) 36 J).big) := rfl
  rw [e,listFor]
  cases Direction.decode (CircuitTransfer.target p) y <;> rfl

end CubicHP.Machine.Stack.Coded
