module

public import FccHP.GateTapeTable

/-! Parse the project's actual Format.circuit with any following fields. The unused suffix survives unchanged. -/
@[expose] public section
namespace FccHP.GateTape
open Port (endpoint Fast)
open Program Series NPComplete.CookLevin Verifier
open Format (Input)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k t n m : S → ℕ} {N T M : ℕ}

variable {C : ∀ s, Circuit (t s) (n s)}

def code (A : Circuit T N) := (Format.circuit T N).write A

theorem split (A : Circuit T N) (u : Data) :
    code A ++ u = wires A.left ++ (wires A.right ++
      (truth A.op ++ (unaries (Layout.rank A.out) ++ u))) := by
  change (wires A.left ++ (wires A.right ++ (truth A.op ++ unaries (Layout.rank A.out)))) ++ u = _
  simp only [List.append_assoc]

theorem parse (p : Value src t) (q : Value src n)
    (w : Output src (fun s => code (C s) ++ b s)) :
    RuleCost.Plan src C ∧ Output src b := by
  have a := w.congr (b := fun s => wires (C s).left ++ (wires (C s).right ++
    (truth (C s).op ++ (unaries (Layout.rank (C s).out) ++ b s)))) (fun s => split _ _)
  obtain ⟨l,r⟩ := wiresCost q (fun s => (C s).left) a
  obtain ⟨u,v⟩ := wiresCost q (fun s => (C s).right) r
  obtain ⟨e,g⟩ := truthCost q (fun s => (C s).op) v
  obtain ⟨d,h⟩ := pass g
  exact ⟨⟨p,q,l,u,e,d⟩,h⟩

def packet (A : Circuit T N) := unaries T ++ (unaries N ++ (code A ++ []))

theorem plan (C : ∀ s, Circuit (t s) (n s))
    (p : Output src (fun s => packet (C s))) : RuleCost.Plan src C := by
  obtain ⟨v,w⟩ := pass (i := t) (b := fun s => unaries (n s) ++ (code (C s) ++ [])) p
  obtain ⟨u,a⟩ := pass w
  exact (parse (C := C) v u a).1

end FccHP.GateTape
