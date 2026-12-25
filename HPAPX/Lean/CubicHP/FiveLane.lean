module

public import CubicHP.LeafAction

/-! The full five-lane rule at an isolated center. The transitions are
    ordinary gates of the single word in one of its two directions. -/
@[expose] public section
namespace CubicHP
namespace Spell
open Fold
variable {g m B k : ℕ} {ss : List Strand} {f : Fold (word g m ss)}
  {x n a b v : Site}

def Quiet (f : Fold (word g m ss)) (x n : Site) (k : ℕ) :=
  Transit f x k (acrossGate x n k) ∧
  ∀ t, Across n t → Transit f (x+t) k (acrossGate x n k+t)

structure Exchange (f : Fold (word g m ss)) (x n a b : Site) : Prop where
  pivot : Pivot f x n a b
  left : Transit f x 1 (x+b)
  right : Transit f (acrossGate x n 2) 1 (acrossGate x n 2+a)
  rest : ∀ t, Across n t → t ≠ a → t ≠ b → Transit f (x+t) 2 (acrossGate x n 2+t)

theorem Pivot.exchange (p : Pivot f x n a b) (cross : Cross f x n) (h : Roles B ss)
    (w : f.Width x n 2) (c : Clear f (50*B+130) x) : Exchange f x n a b := by
  have left := p.reflect cross h w c.ready.weaken
  have right := p.reflect_far (cross.next h c w).1 h w
    (c.ready.near (across_two_near x w.start.1.unit))
  refine ⟨p,left,right,?_⟩
  intro t tr ne diff
  obtain ⟨q,y,r⟩ := transit_at (cross.leaf t tr).1 (c.ready.move tr.unit)
  rcases cross.action h w c.ready.weaken tr r with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨_,_,u,_⟩
  · exact (diff (add_left_cancel (r.reverse.unique left).2)).elim
  · exact r
  · exact (ne (u.unique p).1).elim

theorem zero_transit (h : Roles B ss) (w : f.Width x n 0) (c : f.Ready 50 x) :
    Transit f x 0 (acrossGate x n 0) := by
  obtain ⟨q,y,u⟩ := transit_at w.start c.weaken
  have law := u.law w.start c (.inl w)
  rcases u.range h with rfl|rfl|rfl|rfl
  · rwa [← (law.1 rfl).2.1]
  · have := w.unique (law.2.1 rfl).1; omega
  · have := w.unique (law.2.2.1 rfl).1.1; omega
  · have := w.unique (law.2.2.2 rfl).1; omega

theorem zero_quiet (h : Roles B ss) (w : f.Width x n 0) (c : f.Ready 51 x) :
    Quiet f x n 0 := by
  refine ⟨zero_transit h w c.weaken,?_⟩
  intro t tr
  rw [← across_slide]
  exact zero_transit h (w.shift (syntax_word ..) c.clean.weaken tr) (c.move tr.unit)

theorem white_transit (h : Roles B ss) (w : f.Width x n 2) (col : White f x)
    (c : f.Ready 50 x) :
    Transit f x 2 (acrossGate x n 2) ∨ f.Lateral (hop x n) n := by
  obtain ⟨q,y,u⟩ := transit_at w.start c.weaken
  have law := u.law w.start c (.inr w)
  rcases u.range h with rfl|rfl|rfl|rfl
  · have := w.unique (law.1 rfl).1; omega
  · obtain ⟨_,_,t,v,_,b⟩ := law.2.1 rfl
    exact .inr ⟨t,v,b⟩
  · left
    rwa [← (law.2.2.1 rfl).1.2.1]
  · obtain ⟨i,rfl,p⟩ := u.four_black h
    exact (white_pos.mp col p).elim

theorem Cross.two_cases (p : Cross f x n) (h : Roles B ss) (w : f.Width x n 2)
    (c : Clear f (50*B+130) x) :
    Quiet f x n 2 ∨ ∃ a b, Exchange f x n a b := by
  by_cases lat : f.Lateral (hop x n) n
  · obtain ⟨a,b,hit⟩ := pivot_from_outer h w p.center.1 c.ready.weaken lat
    exact .inr ⟨a,b,hit.exchange p h w c⟩
  have pass := (white_transit h w p.center.1 c.ready.weaken).resolve_right lat
  refine .inl ⟨pass,?_⟩
  intro t tr
  obtain ⟨q,y,r⟩ := transit_at (p.leaf t tr).1 (c.ready.move tr.unit)
  rcases p.action h w c.ready.weaken tr r with ⟨_,_,u⟩|⟨rfl,rfl,_⟩|⟨_,_,u,_⟩
  · exact (lat u).elim
  · exact r
  · have := (pass.unique (u.reflect p h w c.ready.weaken)).1
    omega

/-- Both the arrival and next departure retain the four transverse
    positions. Quiet gates have width zero or two. At the active gates
    exactly one data path switches leaves and both turns are specified. -/
structure FiveLane (f : Fold (word g m ss)) (x n : Site) (k : ℕ) : Prop where
  start : Cross f x n
  width : f.Width x n k
  far : Cross f (acrossGate x n k) (-n)
  next : Cross f (onward x n k) n
  pattern : (k = 0 ∧ Quiet f x n 0) ∨
    (k = 2 ∧ (Quiet f x n 2 ∨ ∃ a b, Exchange f x n a b))

theorem five_lane (h : Roles B ss) (p : Center f x) (a : f.Three x n)
    (c : Clear f (50*B+130) x) : ∃ k, FiveLane f x n k := by
  have cr := cross h a p c.weaken
  obtain ⟨k,r,w,_⟩ := persistence h a c.ready
  obtain ⟨far,next⟩ := cr.next h c w
  refine ⟨k,cr,w,far,next,?_⟩
  rcases r with rfl|rfl
  · exact .inl ⟨rfl,zero_quiet h w c.ready.weaken⟩
  · exact .inr ⟨rfl,cr.two_cases h w c⟩

end Spell

theorem Graph.five_lane {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)
    (pos : 0 < w) (f : Fold (G.word name)) :
    ∃ Z : Finset Site, Z.card + 4*g ≤ 10^37 * (K w)^6 * (f.deficit+g) ∧
      ∀ x n, x ∉ Z → Spell.Center f x → f.Three x n → ∃ k, Spell.FiveLane f x n k := by
  refine ⟨_,G.two_box_cost name pos f,?_⟩
  intro x n out ctr face
  have low : 1 ≤ K w := by unfold K; omega
  exact Spell.five_lane (G.roles name pos) ctr face
    ((Spell.clear_away out).weaken (by omega))

end CubicHP
