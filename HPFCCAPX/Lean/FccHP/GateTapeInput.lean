module

public import FccHP.GateTapeObjective

/-! Extract objective metadata, gates, objective wires and the baseline from the same source string. -/
@[expose] public section
namespace FccHP.GateTape
open Port (endpoint Fast)
open Program Series NPComplete.CookLevin Verifier
open Format (Input)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k t n m : S → ℕ} {N T M : ℕ}

theorem objective (p : S → Input) (h : Output src (fun s => (p s).pack)) : Objective src p := by
  let q := fun s => modeBit (p s).mode :: inner (p s)
  have w : Output src (fun s => unaries (p s).t ++
      (unaries (p s).n ++ (unaries (p s).m ++ q s))) :=
    h.congr (fun _ => parts _)
  obtain ⟨t,a⟩ := pass w
  obtain ⟨n,b⟩ := pass a
  obtain ⟨m,c⟩ := pass b
  have d : Output src (fun s => code (p s).obj.circuit ++ later (p s)) :=
    c.drop (constant _ 1)
  obtain ⟨g,l⟩ := parse (C := fun s => (p s).obj.circuit) t n d
  obtain ⟨v,u⟩ := wiresCost m (fun s => (p s).obj.bits) l
  exact ⟨m,atBit c (constant src 0),g,v,u⟩

theorem input : Objective Input.pack id := objective id (Program.input _)

end FccHP.GateTape
