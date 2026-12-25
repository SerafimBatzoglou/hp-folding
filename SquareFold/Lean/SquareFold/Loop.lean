module

public import SquareFold.Stack

/-! Caps of arbitrary odd length and restriction of a padded cycle to an
ordinary word. The abstract time variable permits either endpoint of
the last step of the cycle, but only one copy of the initial vertex. -/
@[expose] public section
namespace SquareFold.Rung
open SquareHP

structure Loop (n : ℤ) where
  path : ℤ → Site
  positive : 0 < n
  end_start : path n = path 0
  unique : ∀ i j, 0 ≤ i → i < n → 0 ≤ j → j < n → path i = path j → i=j
  step : ∀ i, 0 ≤ i → i < n → Adj (path i) (path (i+1))

def tick (n s i : ℤ) := if s ≤ i then i-s else n+i-s

namespace Loop
variable {n s : ℤ} (p : Loop n)

theorem tick_bounds {i : ℤ} (hs : 0 ≤ s) (hs' : s < n) (l : 0 ≤ i) (r : i < n) :
    0 ≤ tick n s i ∧ tick n s i < n := by
  unfold tick
  split <;> omega

theorem tick_step {i : ℤ} (hs : 0 ≤ s) (hs' : s < n) (l : 0 ≤ i) (r : i+1 < n) :
    Adj (p.path (tick n s i)) (p.path (tick n s (i+1))) := by
  obtain ⟨a,b⟩ := tick_bounds hs hs' l (show i<n by omega)
  have q := p.step _ a b
  by_cases e : i+1=s
  · rw [show tick n s i + 1 = n by unfold tick; split <;> omega,p.end_start] at q
    rw [show tick n s (i+1)=0 by unfold tick; split <;> omega]
    exact q
  rw [show tick n s (i+1)=tick n s i+1 by unfold tick; split_ifs <;> omega]
  exact q

/-- Open at the word boundary and remove all padding. No physical
vertex of the original word is deleted. -/
def restrict (w : Word) (hn : (w.length:ℤ) ≤ n) (hs : 0 ≤ s) (hs' : s < n) :
    Fold w where
  pos i := p.path (tick n s i.val)
  unique := by
    intro i j e
    obtain ⟨a,b⟩ := tick_bounds hs hs' (Int.natCast_nonneg i.val) (by omega)
    obtain ⟨c,d⟩ := tick_bounds hs hs' (Int.natCast_nonneg j.val) (by omega)
    have eq := p.unique _ _ a b c d e
    apply Fin.ext
    unfold tick at eq
    split_ifs at eq <;> omega
  step := by
    intro i j e
    rw [show (j.val:ℤ)=i.val+1 by omega]
    exact p.tick_step hs hs' (by omega) (by omega)

end Loop

/-- The common shape of either cap. Odd length one is allowed. -/
def arch (c t : ℤ) : Site := if 2*t ≤ c then (0,t) else (1,c-t)
def down (p : Site) : Site := (p.1,-p.2)

variable {c i : ℤ}

theorem down_inj : Function.Injective down := by
  intro p q e
  simp only [down,Prod.mk.injEq] at e
  exact Prod.ext e.1 (by omega)

theorem down_adj {p q : Site} (a : Adj p q) : Adj (down p) (down q) := by
  rw [Fan.adj_iff] at a ⊢
  simp only [down]
  omega

theorem arch_start (a : 0 < c) : arch c 0 = (0,0) := by
  rw [arch,ite_eq_left (by omega)]

theorem arch_finish (a : 0 < c) : arch c c = (1,0) := by
  rw [arch,ite_eq_right (by omega),sub_self]

theorem arch_inj (c : ℤ) : Function.Injective (arch c) := by
  intro i j eq
  unfold arch at eq
  split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> omega

theorem arch_high (a : 0 < i) (b : i < c) : 0 < (arch c i).2 := by
  unfold arch
  split <;> dsimp only <;> omega

theorem arch_step (odd : c%2 = 1) (i : ℤ) : Adj (arch c i) (arch c (i+1)) := by
  unfold arch
  split_ifs <;> simp only [Fan.adj_iff] <;> omega

end SquareFold.Rung
