module

public import CubicHP.Transit

/-! Express a switch in coordinates relative to its center. The first
    and last leaves are distinct and determined by the inner bonds. -/
@[expose] public section
namespace CubicHP
open Fold

theorem inner_slide (x n t : Site) : inner (x+t) n = inner x n+t := by
  rw [inner,inner,hop_slide x n t,add_right_comm _ t n,hop_slide]

theorem inner_inj {x y n : Site} (h : inner x n = inner y n) : x = y := by
  simp only [inner,hop,add_left_inj] at h
  exact h

theorem inner_near {n : Site} (u : n ∈ dirs) (x : Site) : inner x n ∈ box 9 x := by
  have h := box_add (hop_step (x := x) u) (adj_box (adj_add u (hop x n)))
  exact box_add (r := 5) (s := 4) h (hop_step (x := hop x n+n) u)

namespace Spell

variable {g m B : ℕ} {ss : List Strand} {f : Fold (word g m ss)}
  {x n a b u v : Site}

structure Pivot (f : Fold (word g m ss)) (x n a b : Site) : Prop where
  first : Across n a
  last : Across n b
  diff : a ≠ b
  route : Transit f (x+a) 4 (acrossGate x n 2 + b)
  bonds : f.Switch (x+a) n (-a) b

theorem Pivot.inner_left (p : Pivot f x n a b) :
    f.Paired (hop x n+n) (hop x n+n+b) := by
  have d := p.bonds.turn₂
  rw [hop_slide,add_right_comm _ a n,add_neg_cancel_right] at d
  exact d

theorem Pivot.inner_right (p : Pivot f x n a b) :
    f.Paired (inner x n) (inner x n+a) := by
  have d := p.bonds.turn₁
  rw [inner_slide,add_neg_cancel_right] at d
  exact d.flip

theorem Pivot.unique (p : Pivot f x n a b) (q : Pivot f x n u v) : a = u ∧ b = v :=
  ⟨add_left_cancel (p.inner_right.unique q.inner_right),
    add_left_cancel (p.inner_left.unique q.inner_left)⟩

theorem pivot_from_inner (h : Roles B ss) (w : f.Width x n 2) (col : White f x)
    (c : f.Ready (50*B+120) x) (lat : f.Lateral (inner x n) (-n)) :
    ∃ a b, Pivot f x n a b := by
  have ins : Inside f (inner x n) (-n) := by
    refine ⟨w.second_double.1,?_⟩
    rw [inner,hop_back,neg_neg]
    exact w.inner_faces.1
  obtain ⟨t,tr,p⟩ := lat
  have cl : f.Ready (50*B+111) (inner x n) :=
    c.near (inner_near w.start.1.unit x)
  have hit := inner_switch h p tr ins cl
  obtain ⟨k,_,ek⟩ := w.second_double.1.occ
  have parity : k.val % 2 = black ss := by
    obtain ⟨i,rfl,white⟩ := col
    have ne : k.val % 2 ≠ i.val % 2 := by
      rw [ne_eq,← f.parity,ek]
      exact level_inner w.start.1.unit _
    have := black_bound ss
    omega
  obtain ⟨e,i,j,r,v,d,q4,_,_,hr,hv,ne,b,ej,ent,exit⟩ :=
    hit.resolve_left fun z => z.entry_color ek parity
  rw [neg_neg] at hr hv b ej ent
  have ep : f.pos i = x+t := inner_inj (by rw [← ent,inner_slide])
  have er : r = -t := by
    have z := add_left_cancel (a := inner x n) (show inner x n + (t+r) = inner x n + 0 by
      rw [← add_assoc,← exit,add_zero])
    exact eq_neg_of_add_eq_zero_right z
  subst r
  rw [ep] at b ej
  rw [across_slide,add_neg_cancel_right] at ej
  have ht := tr.neg
  rw [neg_neg] at ht
  exact ⟨t,v,ht,hv,by intro eq; subst v; exact ne (neg_add_cancel t),⟨e,q4,i,j,d,ep,ej⟩,b⟩

theorem pivot_from_outer (h : Roles B ss) (w : f.Width x n 2) (col : White f x)
    (c : f.Ready (50*B+120) x) (lat : f.Lateral (hop x n) n) :
    ∃ a b, Pivot f x n a b := by
  have far := outer_persist h w c.weaken col lat
  rw [far_hop] at far
  have r := w.second_double.reverse
  rw [neg_neg] at r
  have cl : f.Ready 5 (inner x n) := c.near (inner_near w.start.1.unit x)
  have other := far.neg
  rw [neg_neg] at other
  have u := r.parallel_pair (syntax_word ..) (cl.clean.move w.start.1.unit) other
  rw [add_neg_cancel_right] at u
  exact pivot_from_inner h w col c u

end Spell
end CubicHP
