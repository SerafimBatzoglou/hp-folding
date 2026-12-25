module
public import TriAPX.InlayTime

/-! Interleaving of disjoint sets of triples, translation of a complete
text and the two ordinary frames on the combined clock. -/
@[expose] public section
namespace TriAPX.Program.Scan
open CubicHP.Machine CubicHP.Machine.Stack Slots
variable {U R : Type} {k : U → R} {x : U → Tape} {A B : U → Type}

theorem delay {D : ∀ u, Triples (A u)} (h : Scan k x D) {n : U → ℕ} (d : Count k x n) :
    Scan k x (fun u => (D u).delay (n u)) := by
  refine ⟨d.add h.span,?_⟩
  intro V f z p src q
  apply h.find V f z (fun v a b => p v (n (f v)+a) b) src
  intro W g y a b t i j
  exact q W g y _ _ t ((Pins.count_from (Pins.count_from d src) t).add i) j

theorem mix {D : ∀ u, Triples (A u × Bool)} {E : ∀ u, Triples (B u × Bool)}
    (o : ∀ u, (D u).Overlay (E u)) (a : Scan k x D) (b : Scan k x E) :
    Scan k x (fun u => (o u).mix) := by
  refine ⟨a.span,?_⟩
  intro V f z p src q
  apply ((a.find V f z p src q).or (b.find V f z p src q)).iff
  intro v
  constructor
  · rintro (⟨⟨i,r⟩,h⟩|⟨⟨i,r⟩,h⟩)
    · exact ⟨(.inl i,r),h⟩
    exact ⟨(.inr i,r),h⟩
  rintro ⟨⟨i|i,r⟩,h⟩
  · exact Or.inl ⟨(i,r),h⟩
  exact Or.inr ⟨(i,r),h⟩

variable {n : U → ℕ} {S : ∀ u, GuardScale (n u)}

structure Frames (k : U → R) (x : U → Tape) {n : U → ℕ} (S : ∀ u, GuardScale (n u)) :
    Prop where
  initial : Count k x (fun u => (S u).initial)
  step : Count k x (fun u => (S u).step)
  unit : ∀ b, Scan k x (fun u => ((S u).unit b).frameText)

theorem Frames.start (h : Frames k x S) (b : Bool) :
    Count k x (fun u => (S u).start b) := by
  cases b
  · simpa only [GuardScale.start,Bool.false_eq_true,↓reduceIte] using h.initial
  simpa only [GuardScale.start,↓reduceIte] using (h.initial.add (h.unit false).span).add h.step

theorem Frames.span (h : Frames k x S) : Count k x (fun u => (S u).span) :=
  ((h.start true).add (h.unit true).span).add h.step

theorem Frames.joint (h : Frames k x S) {D : ∀ u, Triples (A u × Bool)}
    (d : Scan k x D) : Scan k x (fun u => (S u).joint (D u)) := by
  have a := d.delay h.span
  refine ⟨a.span,?_⟩
  intro V f z p src q
  have part (b : Bool) := (h.unit b).find V f z
    (fun v i j => p v ((S (f v)).start b+i) j) src (by
      intro W g y r s t i j
      exact q W g y _ _ t ((Pins.count_from (Pins.count_from (h.start b) src) t).add i) j)
  apply ((a.find V f z p src q).or ((part false).or (part true))).iff
  intro v
  simp only [GuardScale.joint,GuardScale.assemble,Triples.Inlay.host]
  constructor
  · rintro (⟨⟨i,r⟩,e⟩|⟨⟨i,r⟩,e⟩|⟨⟨i,r⟩,e⟩)
    · exact ⟨(.inl i,r),e⟩
    · exact ⟨(.inr (false,i),r),by
        simp only [Triples.Inlay.pos,Triples.Inlay.localText,Triples.facing,
          Bool.false_eq_true,↓reduceIte,Triples.Inlay.tag]; exact e⟩
    exact ⟨(.inr (true,i),r),by
      simp only [Triples.Inlay.pos,Triples.Inlay.localText,Triples.facing,
        Bool.false_eq_true,↓reduceIte,Triples.Inlay.tag]; exact e⟩
  rintro ⟨⟨i|⟨b,i⟩,r⟩,e⟩
  · exact Or.inl ⟨(i,r),e⟩
  simp only [Triples.Inlay.pos,Triples.Inlay.localText,Triples.facing,
    Bool.false_eq_true,↓reduceIte,Triples.Inlay.tag] at e
  cases b
  · exact Or.inr (Or.inl ⟨(i,r),e⟩)
  exact Or.inr (Or.inr ⟨(i,r),e⟩)

end TriAPX.Program.Scan
