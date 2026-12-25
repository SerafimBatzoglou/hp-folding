module
public import TriAPX.TripleTime

/-! Read each H/P bit by testing for a hit in one of the three
blocks of an occurrence. Padding is part of the explicit tape. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack

def covered (i a b : ℕ) := a ≤ i ∧ i ≤ a+4*b ∧ (i-a)%2 = 0

def inTriple (pad i a b : ℕ) := ∃ r : Fin 3,
  covered i (pad+(a+3*r.val+(if r = 2 then 4*b else 0))) (if r = 1 then b else 0)

theorem hit {α : Type} [Fintype α] (B : Triples α) (i : ℕ) :
    B.spelling.letter i = .H ↔
    ∃ a, inTriple B.spelling.pad i (B.pos a) (B.tag a) := by
  simp only [Spelling.letter]
  rw [ite_eq_left_iff]
  simp only [Spelling.base,Triples.spelling,Triples.startAt,Triples.label,
    reduceCtorEq,imp_false,not_not,Prod.exists,inTriple,covered]

variable {U R : Type} {k : U → R} {x : U → Tape} {i a b d : U → ℕ}

theorem cover (index : Count k x i) (start : Count k x a) (size : Count k x b) :
    Check k x (fun u => covered (i u) (a u) (b u)) :=
  (Check.le start index).and ((Check.le index (start.add ((Count.const k x 4).mul size))).and
    (Check.eq ((index.sub start).modulo (.const _ _ 2) (fun _ => by decide)) (.const _ _ 0)))

theorem triple (pad : Count k x d) (index : Count k x i) :
    Query k x (fun u => inTriple (d u) (i u)) := by
  intro W f z a b src pos tag
  have t (r : Fin 3) :=
    cover (Pins.count_from index src)
      ((Pins.count_from pad src).add ((pos.add (.const _ _ (3*r.val))).add
        (Count.choose (Fast.const _ _ [decide (r = 2)]) ((Count.const _ _ 4).mul tag)
          (.const _ _ 0))))
      (Count.choose (Fast.const _ _ [decide (r = 1)]) tag (.const _ _ 0))
  apply ((t 0).or ((t 1).or (t 2))).iff
  intro w
  simp only [inTriple,Fin.exists_fin_succ,Fin.exists_fin_zero,or_false]
  rfl

namespace Scan
variable {A : U → Type} {B : ∀ u, Triples (A u)}

theorem pad (h : Scan k x B) : Count k x (fun u => (B u).spelling.pad) :=
  ((((Count.const k x 2).mul h.span).succ).pow 2).succ

theorem width (h : Scan k x B) : Count k x (fun u => (B u).spelling.width) :=
  (h.pad.add h.span).succ.add h.pad

theorem letter [∀ u, Fintype (A u)] (h : Scan k x B) (idx : Count k x i) :
    Check k x (fun u => (B u).spelling.letter (i u) = .H) :=
  (h.find U id x _ (Fast.refl _ _) (triple h.pad idx)).iff fun _ => (hit _ _).symm

end Scan
end TriAPX.Program
