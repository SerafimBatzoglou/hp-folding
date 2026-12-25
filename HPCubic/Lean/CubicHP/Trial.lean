module

public import CubicHP.MarkChain

/-! Compress a first bad prefix to its last eleven marks. Positive
window indices name actual marks. Index zero is always the origin.
The score, position and excess at a retained index still include
all earlier contributions. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan.Chain

structure Trial (n s : ℕ) where
  c : Chain
  rules : Rules c
  k : ℕ
  start : 1 ≤ k
  stop : k ≤ c.n
  width : n = min k 11
  value : c.score k = s
  bad : 10*s ≤ c.excess k
  prior : ∀ i < k, c.excess i ≤ max 1 (10*c.score i - 1)

namespace Trial

variable {n s : ℕ} (t : Trial n s)

def ix (i : ℕ) := if i = 0 then 0 else t.k - n + i
def b (i : ℕ) := t.c.site (t.ix i)
def v (i : ℕ) := t.c.score (t.ix i)
def e (i : ℕ) := t.c.excess (t.ix i)
def w (i : ℕ) := t.c.wide (t.ix i)
def y (i : ℕ) := t.c.length (t.ix i)

theorem zero : t.b 0 = 0 ∧ t.v 0 = 0 ∧ t.e 0 = 0 ∧ t.w 0 = 0 :=
  t.rules.empty

theorem last : t.v n = s ∧ 10*s ≤ t.e n := by
  have := t.start
  have := t.width
  have a : t.ix n = t.k := by unfold ix; split <;> omega
  unfold v e
  rw [a]
  exact ⟨t.value,t.bad⟩

theorem range {j : ℕ} (h : j ≤ n) : j ≤ t.ix j ∧ t.ix j ≤ t.c.n := by
  have := t.width
  have := t.stop
  unfold ix
  split <;> omega

theorem monotone {i j : ℕ} (h : i < j) : t.ix i < t.ix j := by
  unfold ix
  split_ifs <;> omega

theorem dist {i j : ℕ} (h : i < j) : j-i ≤ t.ix j-t.ix i := by
  unfold ix
  split_ifs <;> omega

theorem prev {i : ℕ} (a : 0 < i) (h : n < 11 ∨ 1 < i) :
    t.ix (i-1) = t.ix i - 1 := by
  have := t.width
  unfold ix
  split_ifs <;> omega

theorem prior_limit {j : ℕ} (h : j < n) : t.e j ≤ max 1 (10*t.v j - 1) := by
  apply t.prior
  have := t.width
  unfold ix
  split <;> omega

theorem capacity {j : ℕ} (h : j ≤ n) :
    t.e j + 6*j + 2*t.w j ≤ 3*(5*t.b j/3) := by
  obtain ⟨l,u⟩ := t.range h
  have := t.rules.capacity _ u
  unfold b e w
  omega

theorem site_bound {j : ℕ} (h : j ≤ n) : t.b j ≤ 138 :=
  (t.rules.limits _ (t.range h).2).1

theorem order {i j : ℕ} (a : i < j) (h : j ≤ n) :
    t.b i + (j-i) + (if i = 0 then 1 else 0) ≤ t.b j ∧
    t.v i ≤ t.v j ∧ t.e i + (j-i) ≤ t.e j ∧ t.w i ≤ t.w j := by
  have inc := t.monotone a
  have lim := (t.range h).2
  have d := t.dist a
  have all : ∀ r, t.ix i < r → r ≤ t.c.n →
      t.c.site (t.ix i) + (r-t.ix i) + (if i = 0 then 1 else 0) ≤ t.c.site r ∧
      t.c.excess (t.ix i) + (r-t.ix i) ≤ t.c.excess r ∧ t.c.wide (t.ix i) ≤ t.c.wide r := by
    intro r
    induction r with
    | zero => omega
    | succ r ih =>
      intro l u
      have step := t.rules.step (r+1) (by omega) u
      have gap := t.rules.gap (r+1) (by omega) u
      have site := (t.rules.ordered r (r+1) (by omega) u).1
      simp only [Nat.add_sub_cancel] at step gap
      by_cases z : t.ix i < r
      · have := ih z (by omega)
        omega
      · have eq : r = t.ix i := by omega
        subst r
        by_cases b : i = 0
        · subst i
          have := t.rules.first
          have := t.rules.empty
          simp only [ix, ↓reduceIte, Nat.zero_add] at *
          omega
        · simp only [b, ↓reduceIte]
          omega
  have y := all _ inc lim
  have z := (t.rules.ordered _ _ inc lim).2
  unfold b v e w
  omega

theorem gap {j : ℕ} (a : 0 < j) (h : j ≤ n) :
    t.w (j-1) + (if t.b (j-1)+1 < t.b j then 1 else 0) ≤ t.w j := by
  by_cases z : j = 1
  · subst j
    have r := (t.range h).2
    have l := (t.range h).1
    have firstGap := t.rules.gap 1 (by decide) (by omega)
    have := t.rules.first
    have := t.rules.empty
    have all : ∀ k, 1 ≤ k → k ≤ t.c.n → 1 ≤ t.c.wide k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro p q
        by_cases e : k = 0
        · subst k
          rw [firstGap]
          have g := t.rules.empty
          change 1 ≤ t.c.wide 0 + (if t.c.site 0 + 1 < t.c.site 1 then 1 else 0)
          split <;> omega
        · have := ih (by omega) (by omega)
          have g := t.rules.gap (k+1) (by omega) q
          simp only [Nat.add_sub_cancel] at g
          omega
    have := all _ l r
    have := t.zero
    change t.w 0 + _ ≤ t.c.wide (t.ix 1)
    split <;> omega
  · obtain ⟨l,u⟩ := t.range h
    have g := t.rules.gap _ (by omega : 0 < t.ix j) u
    unfold w b
    rw [t.prev a (.inr (by omega)),g]

theorem step {j : ℕ} (a : 0 < j) (h : j ≤ n) (p : n < 11 ∨ 1 < j) :
    3 ≤ t.y j ∧ t.e j + 6 ≤ t.e (j-1) + 3*t.y j := by
  obtain ⟨l,u⟩ := t.range h
  have g := t.rules.step _ (by omega : 0 < t.ix j) u
  unfold e y
  rw [t.prev a p]
  exact ⟨g.1,g.2.2⟩

theorem single {m j : ℕ} (a : m < j) (h : j ≤ n) :
    t.b j - t.b m ≤ Rect.sites (t.v j - t.v m) ∨
    t.y j ≤ Rect.supply (t.v j - t.v m) :=
  t.rules.single _ _ (t.monotone a) (t.range h).2

theorem pool {m i j : ℕ} (a : m < i) (r : i < j) (h : j ≤ n) (p : n < 11 ∨ 1 < i) :
    let z := t.v j - t.v m + 3*(t.b j - t.b i)
    t.b i - t.b m ≤ Rect.sites z ∨
      t.e j + 6*(j-i+1) + 2*t.w j ≤ t.e (i-1) + 2*t.w i + 3*Rect.supply z := by
  have g := t.rules.pool _ _ _ (t.monotone a) (t.monotone r).le (t.range h).2
  dsimp only [b,e,w,v] at *
  rw [t.prev (by omega : 0 < i) p]
  have := t.dist r
  omega

theorem close {m i j : ℕ} (a : m < i) (r : i < j) (h : j ≤ n)
    (x : t.b m+2 ≤ t.b i) (q : t.b j-t.b i ≤ 3) (y : t.b j-t.b i+2 ≤ t.y j) :
    let u := t.b j-t.b i
    t.v m+u+(if u+3 ≤ t.y j then 4 else 2) ≤ t.v j :=
  t.rules.close _ _ _ (t.monotone a) (t.monotone r) (t.range h).2 x q y

theorem triple (a : 3 ≤ n) (h : n < 11) (x : t.b 2 = t.b 1+1)
    (y : t.b 3 = t.b 2+1) (z : t.v 3 ≤ 6) : t.e 3 ≤ 57 := by
  have := t.width
  have := t.stop
  have f (i : ℕ) : t.ix i = i := by unfold ix; split <;> omega
  simp only [b,v,e,f] at x y z ⊢
  exact t.rules.triple (by omega) x y z

end Trial

def Exclusions : Prop :=
  ∀ n, 1 ≤ n → n ≤ 11 → ∀ s, 1 ≤ s → s ≤ ceiling n → Trial n s → False

theorem of_exclusions (ex : Exclusions) : Bound := by
  intro c a paid
  suffices ok : ∀ k ≤ c.n, 0 < c.score k → c.excess k + 1 ≤ 10*c.score k from
    ok c.n le_rfl paid
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r p
    have pos : 0 < k := by
      by_contra! z
      have e : k = 0 := by omega
      rw [e,a.empty.2.1] at p
      omega
    by_contra! bad
    have cap : c.score k ≤ ceiling (min k 11) := by
      by_cases h : k ≤ 11
      · rw [min_eq_left h]
        exact (a.limits _ r).2.2
      rw [min_eq_right (by omega : 11 ≤ k)]
      have := (a.limits _ r).2.2
      have := range_limit (k%10)
      have : ceiling 11 = 50 := by decide
      unfold ceiling at *
      have : k%10 ≠ 0 → limit (k%10) ≤ 68 := by
        intro z
        unfold limit
        split <;> omega
      by_cases z : k%10 = 0
      · have : 2 ≤ k/10 := by omega
        omega
      · specialize this z
        omega
    refine ex _ (by omega) (by omega) _ p cap ⟨c,a,k,pos,r,rfl,rfl,by omega,?_⟩
    intro i l
    by_cases z : i = 0
    · subst i
      have := a.empty
      omega
    by_cases x : c.score i = 0
    · have := a.zero _ (by omega) (by omega) x
      omega
    have := ih i l (by omega) (by omega)
    omega

end CubicHP.Ratio.LocalPlan.Chain
