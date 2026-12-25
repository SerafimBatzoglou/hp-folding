module

public import FccHP.TemplateEdge

/-! The final substitution is mixed-radix arithmetic on one of two endpoint identifiers or the test identifier. -/
@[expose] public section
namespace FccHP.Template
open Table Table.Network
variable {V W I A : Type}

open Iterate

def key (v i : ℕ) (u : Bool → ℕ) (a : Number A) : Slot Bool Unit A → ℕ
  | .inl (b,x) => ((a.arr Number.bit).id x).val + (a.arr Number.bit).size * u b
  | .inr (_,x) => v*(a.arr Number.bit).size +
      ((((a.prod a).arr Number.bit).id x).val + ((a.prod a).arr Number.bit).size*i)

theorem rank (v : Number V) (m : Number I) (a : Number A)
    (u : Bool → V) (i : I) (z : Slot Bool Unit A) :
    ((Number.slot v m a).id (put u i z)).val =
      key v.size (m.id i).val (fun b => (v.id (u b)).val) a z := by
  rcases z with ⟨_,_⟩|⟨_,_⟩ <;> rfl

def template (R : A × A → Bit) (q : Pins Bool A) (s : Schedule A A) :=
  (single R).issue q ((),s)

theorem answer (G : Network V I A) (p : Pins V A) (i : I) (s : Schedule A A) :
    (G.issue p (i,s)).check = (template (G.test i) (p ∘ endpoints G i) s).check := by
  rw [localize]
  rfl

theorem address (G : Network V I A) (p : Pins V A) (i : I) (s : Schedule A A)
    (v : Number V) (m : Number I) (a : Number A) (j : Fin 4) :
    ((Number.slot v m a).id ((G.issue p (i,s)).atBit j)).val =
      key v.size (m.id i).val (fun b => (v.id (endpoints G i b)).val) a
        ((template (G.test i) (p ∘ endpoints G i) s).atBit j) := by
  rw [localize]
  exact rank v m a _ i _
end FccHP.Template
