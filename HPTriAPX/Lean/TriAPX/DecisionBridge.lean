module
public import TriAPX.SortedHardness

/-! Separate the already polynomial NP source from the remaining
time proof for encoding the triangular formula as a word. -/
@[expose] public section
namespace TriAPX

theorem Patch.Single.exactCeiling (A : Patch.Single) :
    2*ceiling A.word + (starts A.word).card = 4*(hs A.word).card := by
  have e := A.U.valid.host.loss (A.P.inventory A.U A.count).even (TriAPX.line A.word)
  have d := deficit_eq (TriAPX.line A.word) A.isolated
  have l := (TriAPX.line A.word).score_le_ceiling A.isolated
  change deficit (TriAPX.line A.word) = 2*(ceiling A.word-(TriAPX.line A.word).score) at e
  omega

namespace Decision
open NPComplete.CookLevin CubicHP.Machine Source.Ternary

def separated (k : ℕ) (w : Word) (yes : Prop) :=
  Isolated w ∧ 0 < ceiling w ∧
  2*ceiling w + (starts w).card = 4*(hs w).card ∧
  (yes → optimum w = ceiling w) ∧
  (¬yes → k*optimum w ≤ (k-1)*ceiling w)

theorem Input.ready (I : Input) {p : Prop} (a : p → I.yes) (b : ¬p → I.no) :
    separated gap.K I.word p := by
  obtain ⟨iso,pos,_⟩ := gap.shape I.F I.live I.sorted
  exact ⟨iso,pos,(gap.host I.F I.live I.sorted).exactCeiling,fun h =>
    gap.yes I.F I.live I.sorted (a h),fun h =>
      (gap.no I.F I.live I.sorted I.bounded (b h)).2.2⟩

theorem source :
    1 < gap.K ∧ ∀ {α : Type} (enc : α → Tape) (L : α → Prop), InNP enc L →
      ∃ f : α → Input, Poly enc Input.tape f ∧
        ∀ x, separated gap.K (f x).word (L x) := by
  refine ⟨gap.large,?_⟩
  intro α enc L h
  obtain ⟨f,t,e⟩ := sortedHard h
  exact ⟨f,t,fun x => (f x).ready (e x).1.mp (e x).2.mp⟩

/-- Uniform fixed-gap NP hardness in the TM0 model. The output tape is
exactly one bit per HP letter. -/
def FixedGapHard : Prop :=
  ∃ k : ℕ, 1 < k ∧ ∀ {α : Type} (enc : α → Tape) (L : α → Prop), InNP enc L →
    ∃ g : α → Word, Poly enc (binary ∘ Binary.bits) g ∧
      ∀ x, separated k (g x) (L x)

/-- Conditional only on the program producing the one-level word. -/
theorem of_word_time (time : Poly Input.tape (binary ∘ Binary.bits) Input.word) :
    FixedGapHard := by
  refine ⟨gap.K,source.1,?_⟩
  intro α enc L h
  obtain ⟨f,t,e⟩ := source.2 enc L h
  obtain ⟨a⟩ := t
  obtain ⟨b⟩ := time
  refine ⟨Input.word ∘ f,⟨a.comp b⟩,?_⟩
  intro x
  rw [Function.comp_apply]
  exact e x

end Decision
end TriAPX
