module
public import TriAPX.UnitText

/-! Strip traces before adding the terminal P runs. They transfer to
any fold agreeing with the route on the indicated interval. -/
@[expose] public section
namespace TriAPX.Triples
open Finset
variable {α : Type} {B : Triples (α × Bool)} {P : Route} {S : Finset α}

structure Traces (B : Triples (α × Bool)) (P : Route) (S : Finset α) where
  length : (B.s : ℤ) = P.len
  place : α → Site → Site
  unique : ∀ a ∈ S, Function.Injective (place a)
  step : ∀ a ∈ S, ∀ x y, Adj x y → Adj (place a x) (place a y)
  rev : α → Bool → Bool
  first : ∀ a ∈ S, ∀ t, 1 ≤ B.pos (a,t)
  last : ∀ a ∈ S, ∀ t, B.pos (a,t) + 4*B.tag (a,t) + 7 ≤ B.s
  trace : ∀ a ∈ S, ∀ t i, 0 ≤ i → i ≤ Strip.steps (B.tag (a,t)) →
    P.atTime ((B.pos (a,t) : ℤ)-1+i) = place a (Strip.walk (B.tag (a,t)) t (rev a t) i)

variable [Fintype α]

def Agrees (B : Triples (α × Bool)) (P : Route) (f : Fold B.word) :=
  ∀ i : Idx B.word, B.spelling.pad ≤ i.val → i.val ≤ B.spelling.pad+B.s →
    f.pos i = P.atTime ((i.val : ℤ)-B.spelling.pad)

def Traces.visits (D : B.Traces P S) {f : Fold B.word} (h : B.Agrees P f) : B.Visits f S where
  place := D.place
  unique := D.unique
  step := D.step
  rev := D.rev
  trace a ha t i lo hi := by
    have x := D.first a ha t
    have y := D.last a ha t
    have z := B.offset_eq (a,t)
    have v : i ≤ 4*(B.tag (a,t) : ℤ)+8 := hi
    have u : (B.socket (a,t) i lo hi).val = B.offset (a,t)+i.toNat := rfl
    rw [h _ (by omega) (by omega),show (((B.socket (a,t) i lo hi).val : ℤ)-B.spelling.pad) =
      ((B.pos (a,t) : ℤ)-1+i) by omega]
    exact D.trace a ha t i lo hi

theorem Traces.optimal (D : B.Traces P univ) (paired : B.Paired) {f : Fold B.word}
    (h : B.Agrees P f) : f.score = ceiling B.word ∧ optimum B.word = ceiling B.word :=
  B.saturated paired ((D.visits h).strips paired)

end TriAPX.Triples
