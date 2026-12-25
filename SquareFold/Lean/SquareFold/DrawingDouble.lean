module

public import SquareFold.DrawingTurn

/-! Both double openings in the insertion alphabet. First construct
the vertical opening by turning the right end of a single. Rotate
the whole exterior to obtain the horizontal alternative. -/
@[expose] public section
namespace SquareFold.Drawing.Opening
open SquareHP Rung

variable {f : ℕ} {a : ℤ}

def flip (o : Opening f a) (v : valid f) : Opening (Replay.flip f) a where
  toTrail := o.toTrail.reverse.mirror
  start := by
    change reflect (o.path (a-0)) = _
    rw [sub_zero,o.finish,(flip_rules v).2.1]
  finish := by
    change reflect (o.path (a-a)) = _
    rw [sub_self,o.start,(flip_rules v).2.2.1]
  outside i l u h := o.outside (a-i) (by omega) (by omega)
    ((flip_rules v).2.2.2 _ |>.mp h)

structure Double (f : ℕ) (a : ℤ) extends Opening f (a+2) where
  edge : Adj (path 0) (path a)
  pair : 5 ≤ a → Adj (path (a-1)) (path 1)

def elbow (ha : 0 < a) (oa : a%2=1) : Trail (a+2) :=
  (single ha oa).toTrail.join (reach (r := 2) le_rfl rfl)
    (single ha oa).finish (by
      intro i j _ _ l u
      change down (arch a i) ≠ hook 2 j
      intro e
      have y := congrArg Prod.snd e
      simp only [arch,down,hook] at y
      split_ifs at y <;> dsimp only at y <;> omega)

theorem early {ha : 0 < a} {oa : a%2=1} {i : ℤ} (u : i ≤ a) :
    (elbow ha oa).path i = down (arch a i) :=
  Trail.first _ _ u

theorem late {ha : 0 < a} {oa : a%2=1} {i : ℤ} (l : a ≤ i) :
    (elbow ha oa).path i = hook 2 (i-a) :=
  Trail.second _ _ (single ha oa).finish l

theorem box {ha : 0 < a} {oa : a%2=1} {i : ℤ} (l : 0 ≤ i) (u : i ≤ a+2) :
    0 ≤ ((elbow ha oa).path i).1 ∧ ((elbow ha oa).path i).2 ≤ 1 := by
  by_cases b : i ≤ a
  · rw [early b]
    unfold arch
    split <;> simp only [down] <;> omega
  rw [late (by omega)]
  have q := hook_box (i := i-a) (r := 2) (by omega) (by omega)
  exact ⟨q.1,q.2.1⟩

def vertical (ha : 0 < a) (oa : a%2=1) : Double 6 a where
  toTrail := elbow ha oa
  start := by rw [early ha.le,arch_start ha]; rfl
  finish := by rw [late (by omega),show a+2-a=2 by omega]; rfl
  outside i l u := by
    have := box (ha := ha) (oa := oa) l.le u.le
    simp only [free,↓reduceIte]
    omega
  edge := by rw [early ha.le,early le_rfl,arch_start ha,arch_finish ha]; decide
  pair h := by
    rw [early (by omega),early (by omega)]
    exact down_adj (cap_pair _ h)

def clockwise (p : Site) : Site := (p.2,-p.1)

theorem clockwise_inj : Function.Injective clockwise := by
  intro x y h
  simp only [clockwise,Prod.mk.injEq] at h
  exact Prod.ext (by omega) h.1

theorem clockwise_step {p q : Site} (h : Adj p q) : Adj (clockwise p) (clockwise q) := by
  rw [Fan.adj_iff] at h ⊢
  simp only [clockwise]
  omega

def sideways (ha : 0 < a) (oa : a%2=1) : Double 2 a where
  path i := clockwise ((elbow ha oa).path i)
  len := (elbow ha oa).len
  unique _ _ l u v w h := (elbow ha oa).unique _ _ l u v w (clockwise_inj h)
  step i l u := clockwise_step ((elbow ha oa).step i l u)
  start := by rw [early ha.le,arch_start ha]; rfl
  finish := by rw [late (by omega),show a+2-a=2 by omega]; rfl
  outside i l u := by
    have := box (ha := ha) (oa := oa) l.le u.le
    rw [flat_free (by unfold flat; decide)]
    simp only [clockwise,west,east]
    omega
  edge := clockwise_step (vertical ha oa).edge
  pair h := clockwise_step ((vertical ha oa).pair h)

end SquareFold.Drawing.Opening
