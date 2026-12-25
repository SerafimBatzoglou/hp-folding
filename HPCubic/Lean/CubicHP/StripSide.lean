module

public import CubicHP.StripClock

/-! Join one outgoing and one incoming track by an outer turn.
Both pairs of tracks lie in the same bounding rectangle. -/
@[expose] public section
namespace CubicHP.Ratio.Double
open Weave

def last (h : ℕ) (o : Bool) := if o then h/2-1 else (h-1)/2

def Far (h : ℕ) (p : Site) :=
  Zone p ∧ 0 ≤ Y p ∧ ((h/2:ℕ) < X p ∨ ((h-1)/2:ℕ) < Y p)

def Main (p : Site) := Zone p ∧ 0 ≤ Y p ∧ (X p = 1 → Y p = 0 → 0 ≤ Z p)

structure Turn (h : ℕ) (o : Bool) (a : Clock) (n : ℕ) (g : Line) : Prop
    extends Trail g (a (last h o)) (a (n-last h (!o))) where
  first : g (a (last h o)) = peg o false (last h o)
  endAt : g (a (n-last h (!o))) = peg (!o) true (last h (!o))
  far : ∀ i, a (last h o) < i → i < a (n-last h (!o)) → Far h (g i)

def side (h : ℕ) (o : Bool) (a : Clock) (n : ℕ) (g : Line) : Line :=
  join (join (out o a (last h o)) (a (last h o)) g)
    (a (n-last h (!o))) (inward (!o) a n (last h (!o)))

variable {h n i j k : ℕ} {o t : Bool} {a : Clock} {p q : Site} {g : Line}

theorem Lane.main (r : Lane o t n p) : Main p := by
  refine ⟨r.zone,r.y,fun x y => ?_⟩
  rw [r.base y (by omega)]
  split <;> omega

theorem Far.main (r : Far h p) (l : 4 ≤ h) : Main p := by
  exact ⟨r.1,r.2.1,fun _ _ => by have := r.2.2; omega⟩

theorem Far.ne (r : Far h p) (l : 4 ≤ h) (u : Lane o t (last h o) q) : p ≠ q := by
  rintro rfl
  have := r.2.2
  have := u.xmax
  have := u.ymax
  cases o <;> simp [last] at * <;> omega

theorem last_le (o : Bool) (l : h ≤ n) : last h o ≤ n := by
  unfold last; split <;> omega

structure Ready (h : ℕ) (o : Bool) (a : Clock) (n : ℕ) (g : Line) : Prop where
  height : 4 ≤ h
  length : h ≤ n
  asc : Asc a n
  turn : Turn h o a n g

namespace Ready
variable (r : Ready h o a n g)
include r

theorem leaves : out o a (last h o) (a (last h o)) = g (a (last h o)) :=
  (r.asc.out_peg o (last_le _ r.length) le_rfl).trans r.turn.first.symm

theorem returns :
    join (out o a (last h o)) (a (last h o)) g (a (n-last h (!o))) =
      inward (!o) a n (last h (!o)) (a (n-last h (!o))) := by
  rw [joined r.leaves r.turn.bound,r.turn.endAt,r.asc.in_peg _ (last_le _ r.length) le_rfl]

theorem trail : Trail (side h o a n g) (a 0) (a n) := by
  have e := last_le o r.length
  have b := last_le (!o) r.length
  have first := r.asc.out_trail o e
  have mid := first.glue r.turn.toTrail r.leaves (by
    intro i _ l j u w bad
    have f := r.asc.out_lane o e l.le
    rcases w.eq_or_lt with rfl|w
    · rw [bad,r.turn.endAt,← r.asc.in_peg (!o) b le_rfl] at f
      exact Bool.false_ne_true (f.unique (r.asc.in_lane (!o) b le_rfl)).2
    exact (r.turn.far j u w).ne r.height f bad.symm)
  apply mid.glue (r.asc.in_trail (!o) b) r.returns
  intro i _ l j u _ bad
  have g' := r.asc.in_lane (!o) b u.le
  rw [← bad] at g'
  rcases le_or_gt i (a (last h o)) with t|t
  · rw [join_left _ _ t] at g'
    exact Bool.false_ne_true ((r.asc.out_lane o e t).unique g').2
  rw [join_right _ _ t] at g'
  exact (r.turn.far i t l).ne r.height g' rfl

theorem outer (l : i ≤ a (last h o)) :
    side h o a n g i = out o a (last h o) i := by
  rw [side,join_left _ _ (l.trans r.turn.bound),join_left _ _ l]

theorem inner (l : a (n-last h (!o)) ≤ i) :
    side h o a n g i = inward (!o) a n (last h (!o)) i := joined r.returns l

theorem tip (l : a (last h o) ≤ i) (b : i ≤ a (n-last h (!o))) : side h o a n g i = g i := by
  rw [side,join_left _ _ b,joined r.leaves l]

theorem forward (l : k ≤ last h o) : side h o a n g (a k) = peg o false k := by
  have t := last_le o r.length
  rw [r.outer (r.asc.mono l t),r.asc.out_peg o t l]

theorem reverse (l : k ≤ last h (!o)) : side h o a n g (a (n-k)) = peg (!o) true k := by
  rw [r.inner (r.asc.mono (by omega) (by omega)),r.asc.in_peg _ (last_le _ r.length) l]

theorem classify (i : ℕ) :
    let p := side h o a n g i
    Lane o false (last h o) p ∨ Lane (!o) true (last h (!o)) p ∨
    (a (last h o) < i ∧ i < a (n-last h (!o)) ∧ p = g i ∧ Far h p) := by
  dsimp only
  by_cases t : i ≤ a (last h o)
  · rw [r.outer t]
    exact .inl (r.asc.out_lane _ (last_le _ r.length) t)
  by_cases u : a (n-last h (!o)) ≤ i
  · rw [r.inner u]
    exact .inr (.inl (r.asc.in_lane _ (last_le _ r.length) u))
  rw [r.tip (by omega) (by omega)]
  exact .inr (.inr ⟨by omega,by omega,rfl,r.turn.far i (by omega) (by omega)⟩)

theorem main (i : ℕ) : Main (side h o a n g i) := by
  rcases r.classify i with p|p|⟨_,_,_,p⟩
  · exact p.main
  · exact p.main
  exact p.main r.height

end Ready
end CubicHP.Ratio.Double
