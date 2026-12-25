module

public import CubicHP.TipFrame

/-! Transport normalized paths and two chosen contacts back to the
original timestamps, with a single specification for all heights. -/
@[expose] public section
namespace CubicHP.Ratio.Double.Tip
open Weave

structure New (a b : Clock) (x y : Line) (j : Edge) : Prop where
  fst : j.1 ≤ 2
  snd : j.2 ≤ 4
  fresh : (0 < j.1 ∧ j.1 < 2) ∨ (0 < j.2 ∧ j.2 < 4)
  adj : Adj (x (a j.1)) (y (b j.2))

structure Pair (a b : Clock) (x y : Line) : Prop where
  one : Path false (a 2) x
  two : Path true (b 4) y
  apart : ∀ i, i ≤ a 2 → ∀ j, j ≤ b 4 → x i ≠ y j
  hits : ∃ j k, j ≠ k ∧ New a b x y j ∧ New a b x y k

def liftEdge (h : ℕ) (e : Edge) : Edge :=
  (rank h (last h false) 2 e.1, rank h (last h true) 4 e.2)

variable {H : ℕ → Prop} {h n i j k s t d : ℕ} {o : Bool} {a u v : Clock}
  {f x y : Line} {e : Edge}

theorem trail_lag (r : Trail f 0 (t-s)) (l : s ≤ t) (h : ℕ) :
    Trail (fun i => put h (f (lag h s t i))) s t := by
  refine ⟨l,?_,?_⟩
  · intro i il ir j jl jr eq
    have b := r.simple _ (Nat.zero_le _) (show lag h s t i ≤ t-s by unfold lag; split <;> omega)
      _ (Nat.zero_le _) (show lag h s t j ≤ t-s by unfold lag; split <;> omega) (put_inj _ eq)
    unfold lag at b; split at b <;> omega
  intro i il ir
  apply put_adj
  unfold lag
  split
  · rw [show t-i = t-(i+1)+1 by omega]
    exact adj_symm (r.step _ (Nat.zero_le _) (by omega))
  rw [show i+1-s = i-s+1 by omega]
  exact r.step _ (Nat.zero_le _) (by omega)

theorem Path.turn (p : Path o (clock h o k a k) f) (w : Window h o k a n) :
    Turn h o a n (insertPath h o k a f) := by
  rw [clock_span] at p
  have l := w.asc.mono (Nat.le_add_right _ _) w.bound
  constructor
  · rw [w.endAt]
    exact trail_lag p.toTrail l h
  · rw [← put_left w.height o]
    by_cases b : h%2 = 1 <;> simp [insertPath,lag,b,p.finish,p.start]
  · rw [w.endAt,← put_right w.height o]
    by_cases b : h%2 = 1 <;> simp [insertPath,lag,b,p.finish,p.start]
  intro i b c
  rw [w.endAt] at c
  apply Clear.far _ w.height
  apply p.clear <;> unfold lag <;> split <;> omega

theorem primary (p : Series H h u v) : Window h false 2 u h := by
  exact ⟨p.height,p.primary,by have := p.height; simp [last]; omega⟩

theorem secondary (p : Series H h u v) : Window h true 4 v (h+2) := by
  exact ⟨p.height,p.secondary,by have := p.height; simp [last]; omega⟩

theorem New.bonus (r : New (clock h false 2 u) (clock h true 4 v) x y e)
    (p : Series H h u v) :
    Bonus h u v (insertPath h false 2 u x) (insertPath h true 4 v y) (liftEdge h e) := by
  obtain ⟨a,b,c⟩ := rank_mem h (last h false) r.fst
  obtain ⟨l,m,n⟩ := rank_mem h (last h true) r.snd
  have q : h - last h true = last h false+2 := (primary p).endAt
  have t : h+2 - last h false = last h true+4 := (secondary p).endAt
  constructor
  · rw [q]; exact ⟨a,b⟩
  · rw [t]; exact ⟨l,m⟩
  · rw [q,t]; exact r.fresh.imp c n
  exact put_adj _ r.adj

theorem Pair.turns (z : Pair (clock h false 2 u) (clock h true 4 v) x y)
    (p : Series H h u v) :
    Turns h u v (insertPath h false 2 u x) (insertPath h true 4 v y) := by
  have a := primary p
  have b := secondary p
  refine ⟨⟨z.one.turn a,z.two.turn b,?_⟩,?_⟩
  · intro i il ir j jl jr eq
    rw [show h - last h true = last h false+2 from a.endAt] at ir
    rw [show h+2 - last h false = last h true+4 from b.endAt] at jr
    unfold insertPath at eq
    refine z.apart _ ?_ _ ?_ (put_inj h eq) <;> rw [clock_span] <;> unfold lag <;> split <;> omega
  obtain ⟨m,n,r,s,t⟩ := z.hits
  refine ⟨_,_,fun eq => r ?_,s.bonus p,t.bonus p⟩
  exact Prod.ext (rank_inj s.fst t.fst (congrArg Prod.fst eq))
    (rank_inj s.snd t.snd (congrArg Prod.snd eq))

end CubicHP.Ratio.Double.Tip
