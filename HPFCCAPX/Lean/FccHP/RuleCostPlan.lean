module

public import FccHP.UnaryEncoding

/-! Circuit access needs only the two sizes, both wire columns, the four-bit gate tables and the numbered output. -/
@[expose] public section
namespace FccHP.RuleCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Verifier Protect
open Column (Family Read reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src : S → Data} {r : X → Data} {t n : S → ℕ} {C : ∀ s, Circuit (t s) (n s)}

structure Plan (src : S → Data) (C : ∀ s, Circuit (t s) (n s)) : Prop where
  inputs : Value src t
  gates : Value src n
  left : Read src n (fun s i => Layout.rank ((C s).left i))
  right : Read src n (fun s i => Layout.rank ((C s).right i))
  op : ∀ x y, Read src n (fun s i => ((C s).op i x y).toNat)
  out : Value src (fun s => Layout.rank (C s).out)

abbrev Request := Fin 4 ⊕ Bits 4

def view {t n : ℕ} (a : Rule (Vertex t n)) : Request → ℕ
  | .inl j => ((vertices t n).id (a.name j)).val
  | .inr x => (a.pass x).toNat

def gates (n : ℕ) := (Number.fin n).sum (Number.fin 1)
def starts (t : ℕ) := (Number.fin (prime t)).prod (residue (prime t))
def steps (t : ℕ) :=
  (Number.fin (prime t)).prod ((Number.fin t).prod (residue (prime t)))
def ends (t : ℕ) := (Number.fin (Protect.length t)).prod (residue (prime t))

theorem bool (b : S → Bool) (p : Value src (fun s => (b s).toNat)) :
    Code src Number.bool b :=
  p.congr fun s => by cases b s <;> rfl

theorem mapped (b : S → Bool) (p : Value src (fun s => (b s).toNat)) (f : Bool → Bool) :
    Value src (fun s => (f (b s)).toNat) :=
  (bool b p).lookup (fun i _ => (f i).toNat) (fun _ => constant src _)

end FccHP.RuleCost
