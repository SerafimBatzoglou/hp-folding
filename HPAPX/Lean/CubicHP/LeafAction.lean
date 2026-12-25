module

public import CubicHP.Pivot

/-! A leaf in an isolated cross can only go straight, reflect to that
    center, or enter a data switch through that same center. -/
@[expose] public section
namespace CubicHP.Spell
open Fold

variable {g m B : ℕ} {ss : List Strand} {f : Fold (word g m ss)}
  {x n a b y : Site} {q : ℕ}

theorem width_leaf (w : f.Width x n 2) (c : f.Ready 52 x)
    (tr : Across n a) : f.Width (x+a) n 2 ∧ f.Ready 51 (x+a) :=
  ⟨w.shift (syntax_word ..) c.clean.weaken tr,c.move tr.unit⟩

theorem Cross.to_center (p : Cross f x n) (h : Roles B ss) (w : f.Width x n 2)
    (c : f.Ready 52 x) (tr : Across n a) (r : Transit f (x+a) 1 y) :
    y = x ∧ f.Lateral (hop x n) n := by
  obtain ⟨ww,cc⟩ := width_leaf w c tr
  obtain ⟨e,q,i,j,d,ei,rfl⟩ := r
  have law := Transit.law (q := 1) (y := f.pos j) ⟨e,q,i,j,d,ei,rfl⟩
    ww.start cc.weaken (.inr ww)
  obtain ⟨_,_,t,u,eq,bond⟩ := law.2.1 rfl
  have white := (p.leaf a tr).2.adjacent (y := f.pos j)
    (by rw [eq]; exact adj_add u.unit _) (by
      have := (law.2.1 rfl).2.1
      exact this.1.occ)
  have ctr := (d.reverse.center (f := f)).mpr ⟨white_pos.mp white,(e.one_interval h q).1⟩
  rw [eq] at ctr
  have step := p.unique a tr t u ctr
  rw [step,add_neg_cancel_right] at eq
  rw [hop_slide,step,add_neg_cancel_right] at bond
  exact ⟨eq,a,tr,bond.flip⟩

theorem Cross.pivot (p : Cross f x n) (h : Roles B ss) (w : f.Width x n 2)
    (c : f.Ready 52 x) (tr : Across n a) (r : Transit f (x+a) 4 y) :
    ∃ b, Pivot f x n a b ∧ y = acrossGate x n 2 + b := by
  obtain ⟨ww,cc⟩ := width_leaf w c tr
  obtain ⟨_,_,t,v,u,v',ne,bond,eq⟩ := (r.law ww.start cc.weaken (.inr ww)).2.2.2 rfl
  obtain ⟨i,ei,col⟩ := (p.leaf a tr).2
  have ctr : Center f (x+a+t) := by
    rw [← ei] at ww cc bond ⊢
    exact pivot_center h ww col cc u v' bond.turn₂
  have step := p.unique a tr t u ctr
  subst t
  rw [across_slide,add_neg_cancel_right] at eq
  refine ⟨v,⟨tr,v',?_,by rwa [← eq],bond⟩,eq⟩
  rintro rfl
  exact ne (neg_add_cancel _)

theorem Cross.action (p : Cross f x n) (h : Roles B ss) (w : f.Width x n 2)
    (c : f.Ready 52 x) (tr : Across n a) (r : Transit f (x+a) q y) :
    (q = 1 ∧ y = x ∧ f.Lateral (hop x n) n) ∨
    (q = 2 ∧ y = acrossGate x n 2 + a ∧
      f.Paired (hop x n+a) (hop x n+n+a)) ∨
    (q = 4 ∧ ∃ b, Pivot f x n a b ∧ y = acrossGate x n 2 + b) := by
  obtain ⟨ww,cc⟩ := width_leaf w c tr
  have law := r.law ww.start cc.weaken (.inr ww)
  rcases r.range h with rfl|rfl|rfl|rfl
  · have := ww.unique (law.1 rfl).1; omega
  · exact .inl ⟨rfl,p.to_center h w c tr r⟩
  · obtain ⟨⟨_,eq,_⟩,pair,_⟩ := law.2.2.1 rfl
    rw [across_slide] at eq
    rw [hop_slide,add_right_comm _ a n] at pair
    exact .inr (.inl ⟨rfl,eq,pair⟩)
  · exact .inr (.inr ⟨rfl,p.pivot h w c tr r⟩)

theorem Pivot.reflect (p : Pivot f x n a b) (cross : Cross f x n) (h : Roles B ss)
    (w : f.Width x n 2) (c : f.Ready 52 x) : Transit f x 1 (x+b) := by
  obtain ⟨q,z,r⟩ := transit_at (cross.leaf b p.last).1 (c.move p.last.unit)
  rcases cross.action h w c p.last r with ⟨rfl,rfl,_⟩|⟨_,_,bond⟩|⟨_,_,v,_⟩
  · exact r.reverse
  · have e := p.inner_left.flip.unique bond.flip
    have d : n = b := add_left_cancel e
    exact (p.last.ne d.symm).elim
  · exact (p.diff (p.unique v).1).elim

theorem Pivot.reflect_far (p : Pivot f x n a b) (cross : Cross f (acrossGate x n 2) (-n))
    (h : Roles B ss) (w : f.Width x n 2) (c : f.Ready 52 (acrossGate x n 2)) :
    Transit f (acrossGate x n 2) 1 (acrossGate x n 2+a) := by
  obtain ⟨d,u,eq⟩ := cross.pivot h w.reverse_two c p.last.neg p.route.reverse
  rw [across_two_back] at eq
  obtain rfl := add_left_cancel eq
  exact u.reflect cross h w.reverse_two c

end CubicHP.Spell
