module

public import FccHP.Alphabet
public import FccHP.GateSources

/-! Word-only tests for an oriented occurrence and a programmed join.
The two incident maximal intervals are actual pieces of the binary word. -/
@[expose] public section
namespace FccHP.Alphabet
variable {q k M : ℕ} {L : Alphabet q k M} {w : Word} {i j : Idx w}
  {b c : Piece w k M} {x y : Tag q}

structure Leg (L : Alphabet q k M) (i : Idx w) (b : Piece w k M) (x : Tag q) : Prop where
  width : b.half = L.half x
  other : ∃ c : Piece w k M, bonded i = {b.finish,c.finish} ∧ b.finish ≠ c.finish ∧
    c.half = L.half x.flip

theorem Leg.attached (h : L.Leg i b x) : b.finish ∈ bonded i := by
  obtain ⟨_,e,_⟩ := h.other
  rw [e]
  exact Finset.mem_insert_self _ _

theorem Leg.opposite (h : L.Leg i b x) :
    ∃ c : Piece w k M, L.Leg i c x.flip ∧ c.finish ≠ b.finish := by
  obtain ⟨c,e,ne,r⟩ := h.other
  exact ⟨c,⟨r,b,by rw [e,Finset.pair_comm],ne.symm,by rw [Tag.flip_flip,h.width]⟩,ne.symm⟩

theorem Leg.either (h : L.Leg i b x) (ha : c.finish ∈ bonded i) :
    c = b ∨ L.Leg i c x.flip := by
  obtain ⟨d,e,ne,r⟩ := h.other
  rw [e,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with v|v
  · exact .inl (c.unique c.finish_mem (by rw [v]; exact b.finish_mem))
  · have eq := c.unique c.finish_mem (by rw [v]; exact d.finish_mem)
    subst c
    exact .inr ⟨r,b,by rw [e,Finset.pair_comm],ne.symm,by rw [Tag.flip_flip,h.width]⟩

theorem Leg.unequal (h : L.Leg i b x) : Unequal k M i := by
  intro a d u v ne eq
  unfold Piece.len at eq
  rcases h.either u with rfl|g
  · rcases h.either v with rfl|r
    · exact ne rfl
    · have := h.width
      have := r.width
      exact L.unequal x (by omega)
  · obtain ⟨c,e,t,_⟩ := h.other
    have p : a.finish ≠ b.finish := by
      intro ep
      have same := a.unique a.finish_mem (by rw [ep]; exact b.finish_mem)
      subst a
      exact L.unequal x (h.width.symm.trans g.width)
    rw [e,Finset.mem_insert,Finset.mem_singleton] at u v
    have eg : d.finish = b.finish := by
      rcases v with u'|u'
      · exact u'
      · exact (ne ((u.resolve_left p).trans u'.symm)).elim
    have same := d.unique d.finish_mem (by rw [eg]; exact b.finish_mem)
    subst d
    have := g.width
    have := h.width
    exact L.unequal x (by omega)

/-- Exterior caps and chain spacers may fail this local word test. -/
structure Programmed (L : Alphabet q k M) (i : Idx w) : Prop where
  visit : ∃ b : Piece w k M, ∃ x, L.Leg i b x
  partner : ∀ (b : Piece w k M) (x : Tag q), L.Leg i b x →
    ∃ j : Idx w, ∃ c : Piece w k M, ∃ y, Center j ∧ L.Leg j c y ∧
      Along b.start c.start ∧ Tag.Join L.optional x y

theorem Programmed.assigned (g : L.Programmed i) (a : b.finish ∈ bonded i) :
    ∃ x, L.Leg i b x := by
  obtain ⟨c,x,h⟩ := g.visit
  rcases h.either a with rfl|e
  · exact ⟨x,h⟩
  · exact ⟨x.flip,e⟩

/-- A normal program join cannot give a same-row PP step. -/
theorem Leg.join (h : L.Leg i b x) (g : L.Leg j c y) {R T : ℕ} {S : Finset (Idx w)}
    {f : Fold w} (A : f.Dock S R T (R/4) i b) (B : f.Dock S R T (R/4) j c)
    (large : 10^8*M ≤ R) (align : 100*R ≤ T) (edge : Along b.start c.start)
    (pair : Tag.Join L.optional x y) :
    (L.optional x ∧ y = x ∧ B.d = A.d ∧
      (f.pos c.start = f.pos b.start+A.v ∨ f.pos c.start = f.pos b.start-A.v)) ∨
      ∃ r s t, A.Cross B (8*M) r s t := by
  have lo := L.large
  have hi := L.bounds
  rcases A.physical_join B (by omega) hi large align edge with ⟨same,step⟩|across
  · change 100000000*M ≤ R at large
    have eq := (Fold.Dock.same_row (by omega) same step).2.1
    unfold Piece.len at eq
    rcases pair with rfl|⟨p,rfl⟩
    · have := h.width
      have := g.width
      exact (L.normal_ne x (by omega)).elim
    · exact .inl ⟨p,rfl,same,step⟩
  · exact .inr across

end FccHP.Alphabet
