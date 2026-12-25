module

public import CubicHP.Passage
public import CubicHP.Join
public import CubicHP.Exceptions

/-! Unconditional local rigidity for the compiled word. -/
@[expose] public section
namespace CubicHP
open Letter
namespace Fold
variable {w : Word} {f : Fold w} {i : Idx w} {n : Site}

/-- Output of the rigidity argument at a terminal, for either direction
    of the chain. The P sites are certified by word indices and positions. -/
structure LocalStack (f : Fold w) (i : Idx w) (n : Site) : Prop where
  face : f.Face (f.pos i) n
  layer :
    (f.Two (f.pos i) n ∧
      (∀ t, Across n t → f.Two (f.pos i+t) n) ∧
      ∃ j, Along i j ∧ Terminal j ∧
       ((f.pos j = f.pos i + -n ∧ f.Two (f.pos j) (-n)) ∨
        ∃ t, Across n t ∧ f.pos j = f.pos i + t ∧ f.Two (f.pos j) n)) ∨
    (f.Three (f.pos i) n ∧
      (∀ t, Across n t → f.Three (f.pos i+t) n) ∧
      ∃ j k, Along i j ∧ Along j k ∧ i ≠ k ∧ Middle j ∧ Terminal k ∧
        f.pos j = f.pos i + -n ∧ f.pos k = f.pos j + -n)
  join : ∃ p q r j, Bridge i p q r j ∧ f.pos p = f.pos i+n ∧ f.pos q = f.pos p+n ∧
    f.pos r = f.pos q+n ∧ f.pos j = f.pos r+n ∧ f.Face (f.pos j) (-n)

theorem Face.localStack (a : f.Face (f.pos i) n) (s : Syntax w)
    (c : f.Ready 4 (f.pos i)) : f.LocalStack i n := by
  refine ⟨a,?_,?_⟩
  · rcases a.slab s c.clean with d|q
    · obtain ⟨_,j,ij,hj⟩ := d.dimer s c.clean.weaken
      exact Or.inl ⟨d,fun _ tr => d.shift s c.clean.weaken tr,j,ij,hj,
        d.passage s c.clean.weaken ij hj.1⟩
    · exact Or.inr ⟨q,fun _ tr => q.shift s c.clean tr,(q.triple s c.clean).2⟩
  · obtain ⟨k,p,q,r,j,b,e,_⟩ := a.bridge s c
    obtain rfl := f.unique e
    exact ⟨p,q,r,j,b,b.straight s a c⟩

end Fold

/-- For *any* fold of the list compiler output, except in a zone of
    explicitly bounded volume, every terminal has the classified layer
    and straight outward bridge and every HHH is a straight traversal.
    No global assumptions on the walk or the coordinates are made. -/
theorem Spell.rigidity (g m : ℕ) (ss : List Strand) (f : Fold (Spell.word g m ss)) :
    f.deficit + 2*f.score = 4*(hs (Spell.word g m ss)).card ∧
    ∃ Z : Finset Site, Z.card ≤ (f.deficit + 2*ss.length) * 9^3 ∧
    ∀ i, f.pos i ∉ Z →
      (Terminal i → ∃ n, f.LocalStack i n) ∧
      (Middle i → ∀ j k, Along i j → Along i k → k ≠ j →
        f.pos k - f.pos i = -(f.pos j - f.pos i)) := by
  have s := Spell.syntax_word g m ss
  refine ⟨f.degree_budget s.capped,f.seedZone 4,?_,?_⟩
  · exact (f.seedZone_bound s.capped 4).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Spell.exceptions_bound g m ss) _))
  intro i out
  have c := Fold.ready_away s.capped out
  constructor
  · intro t
    obtain ⟨n,a⟩ := Fold.terminal_face f t
    exact ⟨n,a.localStack s c⟩
  · exact fun h _ _ => Fold.middle_straight s h c.clean.weaken

end CubicHP
