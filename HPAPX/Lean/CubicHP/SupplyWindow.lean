module

public import CubicHP.StraightTrack

/-! Assemble the complete interval in an arbitrary physical fold, then
    specialize to the specified one-dimer gate by its absolute address. -/
@[expose] public section
namespace CubicHP.Spell
open Fold

variable {w : Word} {f : Fold w} {a b : ℕ} {l r : List ℕ}

/-- An outcome parameterized in the forward word direction, with the
    earlier terminal black for the first turn and white for the second. -/
def Verdict (f : Fold w) (b : ℕ) (first : Prop) :=
  (first ∧ f.Outcome (f.hi b) (f.axis b) (f.lo (b+11)) (-f.axis (b+11))) ∨
  (¬ first ∧ f.Outcome (f.lo (b+11)) (-f.axis (b+11)) (f.hi b) (f.axis b))

theorem At.interval (p : At w a (2::(passes l ++ 2::r))) (s : Syntax w)
    (h : Plain l) (c : f.Safe a (a+3*span l+54))
    (hit : b = a+16+span l ∨ b = a+16+span l+11+span l)
    {first : Prop} (phase : first ↔ b = a+16+span l) :
    Verdict f b first := by
  have out := p.link s c.sub
  have q := p.tail
  simp only [passes,List.append_assoc,List.singleton_append] at q
  have x := q.straight s h c.sub
  have q1 := At.skip l q
  have t := q1.link s c.sub
  have u := q1.tail
  have bound : f.Safe (a+16+span l+11) (a+16+span l+11+span l.reverse) := by
    rw [span_rev]
    exact c.sub
  have y := u.straight s h.rev bound
  have q2 := At.skip l.reverse u
  rw [span_rev] at q2 y
  have v := q2.link s c.sub
  have z := q2.tail.straight s h c.sub
  have last := (At.skip l q2.tail).link s c.sub
  have pair := physical_pair t v s h x y z out last
  obtain ⟨left,right⟩ := pair.resolve s
  rw [neg_neg,← y.parallel] at right
  rcases hit with rfl|rfl
  · exact .inl ⟨phase.mpr rfl,left⟩
  · exact .inr ⟨fun u => by have := phase.mp u; omega,right⟩

variable {g m B : ℕ} {ss : List Strand}

theorem Event.verdict (e : Event g m ss) (h : Roles B ss) (one : e.q = 1)
    {f : Fold (word g m ss)} {i : Idx (word g m ss)}
    (hit : i = e.left ∨ i = e.right) (c : f.Ready (50*B+100) (f.pos i)) :
    Verdict f e.base (e.left.val % 2 = black ss) := by
  obtain ⟨_,u,l,v,k⟩ := e.one_interval h one
  obtain ⟨⟨p,rfl⟩,⟨t,rfl⟩⟩ := e.interior one k hit c.weaken
  have atp := located g m e.pre e.s e.post
  rw [← e.strand,e.gates,one,k.full,List.append_assoc,List.append_assoc,
    List.singleton_append] at atp
  have full := At.skip p atp
  have len := k.short
  have bound := k.plain.bound
  have ev := k.position
  have phase := (e.turn_parity h one k).1
  rw [span_append,show span [2] = 16 by rfl] at ev phase
  have ix : e.left.val = e.base+3 := rfl
  have jx := e.right_eq
  have ix' : i.val = e.left.val ∨ i.val = e.right.val :=
    hit.imp (congrArg Fin.val) (congrArg Fin.val)
  have base : e.base = offset g m e.pre e.s + span e.l := rfl
  refine full.interval (syntax_word ..) k.plain ?_ (by omega) (by omega)
  intro j lo hi
  exact c.index (by omega) (by omega)

end CubicHP.Spell
