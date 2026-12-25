module
public import TriAPX.SpellTime

/-! An inlay is searched on the outer text and in each insertion.
Reflection subtracts the entire inclusive triple span from the end. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify
variable {U R : Type} {k : U → R} {x : U → Tape}

def atOffset (start span : ℕ) (rev : Bool) (a b : ℕ) :=
  start + if rev then span-(a+4*b+6) else a

theorem Query.offset {p : U → ℕ → ℕ → Prop} (q : Query k x p)
    {start span : U → ℕ} {rev : U → Bool}
    (l : Count k x start) (s : Count k x span) (r : Fast k x (fun u => [rev u])) :
    Query k x (fun u a b => p u (atOffset (start u) (span u) (rev u) a b) b) := by
  intro W f z a b src i j
  have e := i.add ((Count.const _ _ 4).mul j)
  exact q W f z _ _ src ((Pins.count_from l src).add (Count.choose (src.trans (r.pull f))
    ((Pins.count_from s src).sub (e.add (.const _ _ 6))) i)) j

namespace Scan
open Triples
variable {A B C : U → Type} {L : ∀ u, Inlay (A u) (B u) (C u)}

private theorem inside {α β γ : Type} (D : Inlay α β γ) (p : ℕ → ℕ → Prop) :
    ((∃ a, p (D.outer.pos a) (D.outer.tag a)) ∨
      ∃ j a, p (atOffset (D.start j) (D.part j).s (D.rev j) ((D.part j).pos a)
        ((D.part j).tag a)) ((D.part j).tag a)) ↔
      ∃ a, p (D.host.pos a) (D.host.tag a) := by
  have eq (j : β) (a : γ × Bool) :
      D.host.pos (Inlay.inside j a) =
      atOffset (D.start j) (D.part j).s (D.rev j) ((D.part j).pos a) ((D.part j).tag a) := by
    simp only [Inlay.host,Inlay.pos,Inlay.inside,Inlay.localText,facing,atOffset]
    split <;> rfl
  constructor
  · rintro (⟨⟨a,b⟩,h⟩|⟨j,a,h⟩)
    · exact ⟨(.inl a,b),h⟩
    exact ⟨Inlay.inside j a,by rw [eq]; exact h⟩
  rintro ⟨⟨a|⟨j,c⟩,b⟩,h⟩
  · exact Or.inl ⟨(a,b),h⟩
  exact Or.inr ⟨j,(c,b),by rw [← eq]; exact h⟩

theorem inlay (v : ∀ u, Numbering (B u)) (h : Scan k x (fun u => (L u).outer))
    (len : Count k x (fun u => (v u).n))
    (part : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, B (f w)),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => ((v (f w)).idx (j w)).val) →
      Count (fun w => k (f w)) z (fun w => (L (f w)).start (j w)) ∧
      Fast (fun w => k (f w)) z (fun w => [(L (f w)).rev (j w)]) ∧
      Scan (fun w => k (f w)) z (fun w => (L (f w)).part (j w))) :
    Scan k x (fun u => (L u).host) := by
  refine ⟨h.span,?_⟩
  intro V f z p src test
  apply Check.iff _ (fun i => inside (L (f i)) (p i))
  apply (h.find V f z p src test).or
  apply Check.some (fun i => v (f i)) _ (Pins.count_from len src)
  intro W g y j t idx
  obtain ⟨l,r,b⟩ := part W (f ∘ g) y j (t.trans (src.pull g)) idx
  have a : Query (fun w => k (f (g w))) y (fun w => p (g w)) :=
    fun M u m c d s => test M (g ∘ u) m c d (s.trans (t.pull u))
  exact b.find W id y _ (Fast.refl _ _) (a.offset l b.span r)

end Scan
end TriAPX.Program
