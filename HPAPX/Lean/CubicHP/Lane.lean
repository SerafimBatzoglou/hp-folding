module

public import CubicHP.SupplyWindow

/-! Every physical triple face sees a width. Compare an adjacent lane
    whose color is opposite, without prescribing its role in advance. -/
@[expose] public section
namespace CubicHP

theorem black_bound (ss : List Strand) : black ss ≤ 1 := by unfold black; split <;> omega

theorem transverse {n : Site} (h : n ∈ dirs) : ∃ t, Across n t := by
  have a : ∀ u ∈ dirs, ∃ t ∈ dirs, t ≠ u ∧ t ≠ -u := by decide
  obtain ⟨t,m,d,e⟩ := a _ h
  exact ⟨t,m,d,e⟩

namespace Fold
variable {w : Word} {f : Fold w} {x n y v : Site} {k j : ℕ} {p : Prop}

/-- A width observation with extra information on the two suspect widths. -/
structure Lane (f : Fold w) (x n : Site) (k : ℕ) (p : Prop) : Prop where
  obs : f.Width x n k
  range : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4
  four : k = 4 → p
  one : k = 1 → (p ∧ f.Warning x n 2 1) ∨ (¬p ∧ f.Warning x n 1 2)

theorem Lane.zero (a : f.Width x n 0) : f.Lane x n 0 p :=
  ⟨a,.inl rfl,by simp,by simp⟩

theorem Lane.two (a : f.Width x n 2) : f.Lane x n 2 p :=
  ⟨a,by simp,by simp,by simp⟩

theorem Lane.fourth (a : f.Width x n 4) (h : p) : f.Lane x n 4 p :=
  ⟨a,by simp,fun _ => h,by simp⟩

theorem Outcome.black_side (h : f.Outcome x n y v) (a : p) :
    ∃ k, f.Lane x n k p := by
  rcases h with ⟨_,q,_⟩|⟨q,_⟩
  · exact ⟨2,.two q⟩
  · exact ⟨1,q.here,by simp,by simp,fun _ => .inl ⟨a,q⟩⟩

theorem Outcome.white_side (h : f.Outcome x n y v) (a : ¬p) :
    ∃ k, f.Lane y v k p := by
  rcases h with ⟨_,_,q⟩|⟨_,q⟩
  · exact ⟨2,.two q⟩
  · exact ⟨1,q.here,by simp,by simp,fun _ => .inr ⟨a,q⟩⟩

theorem Lane.agree {t : Site} {q : Prop} (a : f.Lane x n k p)
    (b : f.Lane (x+t) n j q) (s : Syntax w) (h : Across n t)
    (c : f.Clean 29 x) (op : p ↔ ¬q) : k = 0 ∨ k = 2 := by
  have r := a.range
  have e := (a.obs.shift s c.weaken h).unique b.obs
  subst j
  rcases r with rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exfalso
    rcases a.one rfl with ⟨u,y⟩|⟨u,y⟩ <;> rcases b.one rfl with ⟨z,d⟩|⟨z,d⟩
    · exact op.mp u z
    · exact y.incompatible s h d
    · exact d.incompatible s h.flip (by rw [add_neg_cancel_right]; exact y)
    · exact u (op.mpr z)
  · exact .inr rfl
  · exact (op.mp (a.four rfl) (b.four rfl)).elim

end Fold
namespace Spell
open Fold
variable {g m B : ℕ} {ss : List Strand} {f : Fold (word g m ss)}
  {n x : Site}

theorem Event.one_lane (e : Event g m ss) (h : Roles B ss) (one : e.q = 1)
    {i : Idx (word g m ss)} (hit : i = e.left ∨ i = e.right)
    (c : f.Ready (50*B+100) (f.pos i)) :
    ∃ v k, f.Lane (f.pos i) v k (i.val % 2 = black ss) := by
  have p := e.verdict h one hit c
  have left : f.hi e.base = f.pos e.left := f.pt_eq rfl
  have right : f.lo (e.base+11) = f.pos e.right := by
    apply f.pt_eq
    change e.base+(6+5*e.q)+1 = _
    rw [one]
  have col := black_bound ss
  have eq := e.right_eq
  rcases hit with rfl|rfl
  · rw [← left]
    rcases p with ⟨a,u⟩|⟨a,u⟩
    · exact ⟨_,u.black_side a⟩
    · exact ⟨_,u.white_side a⟩
  · rw [← right]
    rcases p with ⟨a,u⟩|⟨a,u⟩
    · exact ⟨_,u.white_side (by omega)⟩
    · exact ⟨_,u.black_side (by omega)⟩

theorem Event.lane (e : Event g m ss) (h : Roles B ss)
    {i : Idx (word g m ss)} {z : Site} (hit : i = e.left ∨ i = e.right)
    (a : f.Three (f.pos i) n) (c : f.Ready (50*B+100) (f.pos i))
    (p : f.Alternatives (f.pos i) n z e.q) :
    ∃ k, f.Lane (f.pos i) n k (i.val % 2 = black ss) := by
  rcases e.range h with u|u|u|u
  · exact ⟨0,.zero (p.1 u).1⟩
  · obtain ⟨v,k,r⟩ := e.one_lane h u hit c
    rw [a.1.unique r.obs.start.1 (syntax_word ..) (c.clean.here a.1.occ)]
    exact ⟨_,r⟩
  · exact ⟨2,.two (p.2.2.1 u).1⟩
  · rcases p.2.2.2 u with w|w
    · obtain ⟨l,r⟩ := e.four_black h u
      exact ⟨4,.fourth w.1 (by rcases hit with rfl|rfl <;> assumption)⟩
    · exact ⟨2,.two w.1⟩

theorem lane (h : Roles B ss) (a : f.Three x n) (c : f.Ready (50*B+100) x) :
    ∃ i k, f.pos i = x ∧ f.Lane x n k (i.val % 2 = black ss) := by
  obtain ⟨e,⟨rfl,p⟩|⟨rfl,p⟩⟩ := face_read a c.weaken
  · obtain ⟨k,r⟩ := e.lane h (.inl rfl) a c p
    exact ⟨_,k,rfl,r⟩
  · obtain ⟨k,r⟩ := e.lane h (.inr rfl) a c p
    exact ⟨_,k,rfl,r⟩

/-- Every triple departure in a ready neighborhood sees a complete
    physical gate of width zero or two. -/
theorem widths (h : Roles B ss) (a : f.Three x n) (c : f.Ready (50*B+101) x) :
    f.Width x n 0 ∨ f.Width x n 2 := by
  have s := syntax_word g m ss
  obtain ⟨t,tr⟩ := transverse a.1.unit
  obtain ⟨i,k,ei,p⟩ := lane h a c.weaken
  obtain ⟨j,d,ej,q⟩ := lane h (a.shift s c.clean.weaken tr) (c.move tr.unit)
  have diff := f.adj_parity (i := i) (j := j) (by rw [ei,ej]; exact adj_add tr.unit _)
  have col := black_bound ss
  rcases p.agree q s tr c.clean.weaken (by omega) with rfl|rfl
  · exact .inl p.obs
  · exact .inr p.obs

end Spell
end CubicHP
