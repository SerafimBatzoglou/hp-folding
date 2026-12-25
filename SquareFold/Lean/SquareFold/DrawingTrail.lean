module

public import SquareFold.DrawingFace

/-! A simple walk on a closed integer interval, including both
endpoints. Joining two such walks identifies exactly one site. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

structure Trail (d : ℤ) where
  path : ℤ → Site
  len : 0 ≤ d
  unique : ∀ i j, 0 ≤ i → i ≤ d → 0 ≤ j → j ≤ d → path i = path j → i=j
  step : ∀ i, 0 ≤ i → i < d → Adj (path i) (path (i+1))

namespace Trail
variable {d e c : ℤ} (a : Trail d) (b : Trail e)

def shift (x h : ℤ) : Trail d where
  path i := offset x h (a.path i)
  len := a.len
  unique i j l u p q h' := a.unique i j l u p q (offset_inj _ _ h')
  step i l u := offset_adj _ _ (a.step i l u)

def mirror : Trail d where
  path i := reflect (a.path i)
  len := a.len
  unique i j l u p q h := a.unique i j l u p q (reflect_inj h)
  step i l u := reflect_step (a.step i l u)

def reverse : Trail d where
  path i := a.path (d-i)
  len := a.len
  unique i j l u p q h := by
    have := a.unique _ _ (by omega) (by omega) (by omega) (by omega) h
    omega
  step i l u := by
    rw [show d-i=d-(i+1)+1 by omega]
    exact adj_symm (a.step _ (by omega) (by omega))

def concat (i : ℤ) := if i ≤ d then a.path i else b.path (i-d)

theorem first {i : ℤ} (l : i ≤ d) : a.concat b i = a.path i := ite_eq_left l

theorem second (eq : a.path d = b.path 0) {i : ℤ} (l : d ≤ i) :
    a.concat b i = b.path (i-d) := by
  rcases l.eq_or_lt with rfl|h
  · rw [first _ _ le_rfl,eq,sub_self]
  exact ite_eq_right (by omega)

def Away := ∀ i j, 0 ≤ i → i < d → 0 < j → j ≤ e → a.path i ≠ b.path j

def join (eq : a.path d = b.path 0) (sep : a.Away b) : Trail (d+e) where
  path := a.concat b
  len := add_nonneg a.len b.len
  unique i j il iu jl ju h := by
    by_cases u : i ≤ d ∧ j ≤ d
    · rw [first _ _ u.1,first _ _ u.2] at h
      exact a.unique _ _ il u.1 jl u.2 h
    by_cases v : d ≤ i ∧ d ≤ j
    · rw [second _ _ eq v.1,second _ _ eq v.2] at h
      have := b.unique _ _ (by omega) (by omega) (by omega) (by omega) h
      omega
    by_cases z : i < d
    · rw [first _ _ z.le,second _ _ eq (by omega)] at h
      exact (sep _ _ il z (by omega) (by omega) h).elim
    rw [second _ _ eq (by omega),first _ _ (by omega)] at h
    exact (sep _ _ jl (by omega) (by omega) (by omega) h.symm).elim
  step i l r := by
    by_cases v : i < d
    · rw [first _ _ v.le,first _ _ (by omega)]
      exact a.step i l v
    rw [second _ _ eq (by omega),second _ _ eq (by omega),show i+1-d=i-d+1 by omega]
    exact b.step _ (by omega) (by omega)

def rename (eq : d = c) : Trail c where
  path := a.path
  len := eq ▸ a.len
  unique i j l u p q h := a.unique i j l (by omega) p (by omega) h
  step i l u := a.step i l (by omega)

end Trail

/-- An inward completion is confined to the promised region except
at its two endpoints. -/
structure Fill (f : ℕ) (c : ℤ) extends Trail c where
  start : path 0 = left f
  finish : path c = right f
  inside : ∀ i, 0 < i → i < c → free f (path i)

variable {f g : ℕ} {c : ℤ}

def Fill.weaken (p : Fill g c) (h : f = g ∨ (f < 4 ∧ f &&& g = g)) : Fill f c where
  toTrail := p.toTrail
  start := p.start.trans (weaker h).1
  finish := p.finish.trans (weaker h).2.1
  inside i l u := (weaker h).2.2 _ (p.inside i l u)

end SquareFold.Drawing
