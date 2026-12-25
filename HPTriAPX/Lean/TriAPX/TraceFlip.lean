module
public import TriAPX.HostCount

/-! Reverse the reading of an unpadded trace and transport it through
an injective lattice map. -/
@[expose] public section
namespace TriAPX

theorem Strip.flip_clock (j : ℤ) (top rev : Bool) (t : ℤ) :
    walk j top rev (steps j-t) = walk j top (!rev) t := by
  cases rev <;> simp [walk,clock]

namespace Route

def placed (P : Route) (g : Site → Site) (one : Function.Injective g)
    (step : ∀ x y, Adj x y → Adj (g x) (g y)) : Route where
  len := P.len
  atTime t := g (P.atTime t)
  nonneg := P.nonneg
  step i a b := step _ _ (P.step i a b)
  simple i a b j c d e := P.simple i a b j c d (one e)

def facing (P : Route) (r : Bool) := if r then P.reverse else P

end Route

namespace Triples.Traces
variable {α : Type} {B : Triples (α × Bool)} {P : Route}
  {S : Finset α} (A : B.Traces P S)

def reverse : B.mirror.Traces P.reverse S where
  length := A.length
  place := A.place
  unique := A.unique
  step := A.step
  rev a t := !(A.rev a t)
  first a h t := by
    have := A.last a h t
    simp only [mirror]
    omega
  last a h t := by
    have := A.first a h t
    have := B.stop (a,t)
    simp only [mirror]
    omega
  trace a h t i l u := by
    change i ≤ Strip.steps (B.tag (a,t)) at u
    have g := B.stop (a,t)
    have := A.length
    have v : P.len - (((B.mirror.pos (a,t) : ℤ)-1)+i) =
        ((B.pos (a,t) : ℤ)-1) + (Strip.steps (B.tag (a,t))-i) := by
      simp only [mirror,Strip.steps]
      omega
    change P.atTime (P.len-_) =
      A.place a (Strip.walk (B.tag (a,t)) t (!A.rev a t) i)
    rw [v,A.trace a h t _ (by omega) (by omega),Strip.flip_clock]

def facing (r : Bool) : (B.facing r).Traces (P.facing r) S := by
  cases r
  · exact A
  exact A.reverse

def placed (g : Site → Site) (one : Function.Injective g)
    (step : ∀ x y, Adj x y → Adj (g x) (g y)) :
    B.Traces (P.placed g one step) S where
  length := A.length
  place a := g ∘ A.place a
  unique a h := one.comp (A.unique a h)
  step a h x y v := step _ _ (A.step a h x y v)
  rev := A.rev
  first := A.first
  last := A.last
  trace a h t i l u := congrArg g (A.trace a h t i l u)

end Triples.Traces
end TriAPX
