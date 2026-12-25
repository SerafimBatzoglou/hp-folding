module

public import CubicHP.Pose

/-! A plain passage produces the actual width list in both directions. -/
@[expose] public section
namespace CubicHP.Spell
open Fold

variable {w : Word} {f : Fold w} {a b c q : ℕ} {l r ds : List ℕ}

structure Segment (f : Fold w) (a b : ℕ) (l : List ℕ) : Prop where
  start : f.Pose a
  stop : f.Pose b
  parallel : f.axis b = f.axis a
  forward : f.Track (f.hi a) (f.axis a) l (f.hi b)
  backward : f.Track (f.lo b) (-f.axis b) l.reverse (f.lo a)

theorem Segment.join (p : Segment f a b l) (h : Segment f b c r) :
    Segment f a c (l++r) := by
  have u := h.forward
  rw [p.parallel] at u
  have v := p.backward
  rw [← h.parallel] at v
  exact ⟨p.start,h.stop,h.parallel.trans p.parallel,p.forward.append u,
    by rw [List.reverse_append]; exact h.backward.append v⟩

theorem Alternatives.plain {x n z : Site} (p : f.Alternatives x n z q)
    (h : q = 0 ∨ q = 2) : f.Direct x n z q := by
  rcases h with rfl|rfl
  · exact p.1 rfl
  · exact p.2.2.1 rfl

theorem LinkAt.straight (h : LinkAt f a b q) (s : Syntax w) (u : q = 0 ∨ q = 2) :
    Segment f a b [q] := by
  obtain ⟨w1,eq,endq⟩ := Alternatives.plain h.outwards u
  obtain ⟨w2,rev,_⟩ := Alternatives.plain h.inwards u
  have e := neg_injective (h.after.stop.1.unique endq.1 s (h.r.clean.here endq.1.occ))
  refine ⟨h.before,h.after,e,?_,?_⟩
  · refine .cons ⟨w1,h.l.clean.weaken⟩ ?_
    rw [onward,← eq,← e,h.after.front]
    exact .nil ..
  · rw [List.reverse_singleton]
    refine .cons ⟨w2,h.r.clean.weaken⟩ ?_
    rw [onward,← rev,neg_neg,e,h.before.back_eq]
    exact .nil ..

theorem At.straight (h : At w a (l++ds)) (s : Syntax w) (u : Plain l)
    (p : f.Safe a (a+span l)) : Segment f a (a+span l) l := by
  induction l generalizing a with
  | nil =>
    have z := h.pose s p.sub
    rw [show span [] = 0 by rfl,Nat.add_zero]
    exact ⟨z,z,rfl,.nil ..,.nil ..⟩
  | cons q l ih =>
    rw [List.cons_append] at h
    rw [show span (q::l) = 6+5*q+span l by rfl,← Nat.add_assoc] at p ⊢
    have t := (h.link s p.sub).straight s (u q (by simp))
    exact t.join (ih h.tail (fun k hk => u k (List.mem_cons_of_mem _ hk)) p.sub)

theorem LinkAt.walls (h : LinkAt f a b 2) :
    f.Wall (f.hi a) (f.axis a) 2 ∧ f.Wall (f.lo b) (-f.axis b) 2 :=
  ⟨⟨(h.outwards.2.2.1 rfl).1,h.l.clean.weaken⟩,(h.inwards.2.2.1 rfl).1,h.r.clean.weaken⟩

/-- b and c are the prefix offsets immediately before the two turns. -/
theorem physical_pair {z t : ℕ} (first : LinkAt f b (b+11) 1)
    (second : LinkAt f c (c+11) 1) (s : Syntax w) (h : Plain l)
    (left : Segment f a b l) (mid : Segment f (b+11) c l.reverse)
    (right : Segment f (c+11) z l) (outside : LinkAt f t a 2)
    (last : LinkAt f z (z+16) 2) :
    f.Pair (f.hi b) (f.axis b) (f.lo (b+11)) (-f.axis (b+11))
      (f.hi c) (f.lo (c+11)) (-f.axis (c+11)) l.reverse := by
  refine ⟨h.rev,first.turn s,?_,?_,?_,?_,?_⟩
  · rw [neg_neg,← mid.parallel]
    exact second.turn s
  · rw [left.stop.back_eq]
    refine ⟨_,left.backward,?_⟩
    rw [left.parallel]
    exact outside.walls.2
  · rw [mid.start.front,neg_neg]
    exact mid.forward
  · rw [neg_neg,← mid.parallel,mid.stop.back_eq]
    exact mid.backward
  · rw [right.start.front,neg_neg,List.reverse_reverse]
    refine ⟨_,right.forward,?_⟩
    rw [← right.parallel]
    exact last.walls.1

end CubicHP.Spell
