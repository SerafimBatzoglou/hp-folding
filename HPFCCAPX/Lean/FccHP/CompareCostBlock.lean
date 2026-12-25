module

public import FccHP.CompareCostColumns

/-! Convert numbered rows to the actual gate columns, including an empty block. -/
@[expose] public section
namespace FccHP.CompareCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Valuation Verifier Layout
open Format (Input)
open Column (reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {t : S → ℕ} {T : ℕ} {R : ℚ}

open Flat (Node leftPart rightPart bits)

theorem block (h : Value src n) (f : ∀ s, Fin (n s) → Node)
    (p : Column.Read src n (fun s i => (f s i).left))
    (q : Column.Read src n (fun s i => (f s i).right))
    (u : ∀ x y : Bool, Column.Read src n (fun s i => ((f s i).op x y).toNat)) :
    Columns src (fun s => List.ofFn (f s)) := by
  constructor <;> simp only [List.flatMap_def,List.map_ofFn]
  · exact Batch.each h (fun s i => leftPart (f s i)) p
  · exact Batch.each h (fun s i => rightPart (f s i)) q
  · exact Batch.each h (fun s i => bits (f s i))
      (truth (fun x : Batch.Items n => f x.1 x.2) u)

theorem original {C : ∀ s, Circuit (t s) (n s)} (p : RuleCost.Plan src C) :
    Columns src (fun s => nodes (C s)) :=
  block p.gates (fun s => Flat.entries (C s)) p.left p.right p.op

theorem pack {C : ∀ s, Circuit (t s) (n s)}
    (a : Value src t) (v : Value src n) (p : Columns src (fun s => nodes (C s)))
    (o : Value src (fun s => rank (C s).out)) :
    Output src (fun s => GateTape.packet (C s)) :=
  (a.word.append (v.word.append (p.raw.append o.word))).congr fun s => by
    rw [GateTape.packet,List.append_nil,GateTape.code,Flat.circuit]; rfl

end FccHP.CompareCost
