module

public import FccHP.IssueArrays

/-! Close the two graph-row hypotheses, then instantiate the full logarithmic amplification machine for every positive fixed scale. -/
@[expose] public section
namespace FccHP.Issue
open Program Motion Mix Normalize Power Compare GraphRow
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S : Type} {src : S → Data} {N : S → ℕ} {B : ∀ s, System (N s)}
variable {t n : ℕ} {i : ∀ s, Fin (checksNum (B s).tests (N s) t).size}

theorem writers (t : ℕ) :
    ∃ r c, Fast r ∧ Fast c ∧ GraphRow.queries t r c := by
  obtain ⟨r,p,h⟩ := addresses t
  obtain ⟨c,q,g⟩ := mask t
  exact ⟨r,c,p,q,fun n B _ _ => ⟨h ⟨n,B⟩,g ⟨n,B⟩⟩⟩

theorem step (t : ℕ) :
    ∃ f, Fast f ∧ GraphTape.update t f := by
  obtain ⟨r,c,⟨a⟩,⟨b⟩,h⟩ := writers t
  obtain ⟨e⟩ := GraphRow.machineExpand
  obtain ⟨l⟩ := GraphRow.leftMachine t
  obtain ⟨w⟩ := GraphRow.join a (b.comp e)
  obtain ⟨p⟩ := GraphRow.join l w
  refine ⟨_,GraphRow.machine t p,GraphRow.step ?_⟩
  intro n B g z
  simp only [GraphRow.reduce,(h n B g z).1,Function.comp_apply,(h n B g z).2]

theorem amplification (pos : 0 < t) :
    Nonempty (TM0ComputableInPolyTime GraphTape.input id (GraphTape.output t)) := by
  obtain ⟨r,c,⟨a⟩,⟨b⟩,h⟩ := writers t
  exact GraphRow.amplification pos a b h

end FccHP.Issue
