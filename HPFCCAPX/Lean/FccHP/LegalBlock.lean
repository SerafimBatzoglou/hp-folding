module

public import FccHP.ClockTick

/-! Composition of legal, nonempty lists with known endpoint tags. -/
@[expose] public section
namespace FccHP.Alphabet
variable {q k M : ℕ} {L : Alphabet q k M} {a b c d : Tag q}
  {xs ys : List (Tag q)}

structure Block (L : Alphabet q k M) (a b : Tag q) (xs : List (Tag q)) : Prop where
  path : L.Legal xs
  first : xs.head? = some a
  last : xs.getLast? = some b

theorem Block.append (p : L.Block a b xs) (r : L.Block c d ys)
    (e : Tag.Join L.optional b c.flip) : L.Block a d (xs++ys) := by
  constructor
  · apply List.isChain_append.mpr
    refine ⟨p.path,r.path,?_⟩
    rw [p.last,r.first]
    simpa using e
  · rw [List.head?_append,p.first]; rfl
  · rw [List.getLast?_append,r.last]; rfl

def backwards (xs : List (Tag q)) := xs.reverse.map Tag.flip

theorem Block.reverse (p : L.Block a b xs) : L.Block b.flip a.flip (backwards xs) := by
  constructor
  · apply (List.isChain_map _).mpr
    apply List.isChain_reverse.mpr
    apply List.IsChain.imp _ p.path
    intro x y step
    rw [Tag.flip_flip]
    exact Tag.Join.symm step
  · rw [backwards,List.head?_map,List.head?_reverse,p.last]; rfl
  · rw [backwards,List.getLast?_map,List.getLast?_reverse,p.first]; rfl

theorem Block.triple (p : L.Block a b xs) (start : L.optional a.flip) (stop : L.optional b) :
    L.Block a b (xs ++ backwards xs ++ xs) := by
  have edge : Tag.Join L.optional b b.flip.flip := .inr ⟨stop,Tag.flip_flip _⟩
  exact (p.append p.reverse edge).append p (.inr ⟨start,rfl⟩)

end FccHP.Alphabet
