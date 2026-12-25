module

public import SquareFold.Layer

/-! Stack two layers. The old promise is consumed only on the common
horizontal row. All other possible intersections are separated by height. -/
@[expose] public section
namespace SquareFold.Rung
open SquareHP

variable {d e h x d' e' h' x' : ℤ} {F I G J H K : Prop}

def offset (x h : ℤ) (p : Site) : Site := (x+p.1,h+p.2)

theorem offset_adj {p q : Site} (x h : ℤ) (a : Adj p q) :
    Adj (offset x h p) (offset x h q) := by
  rw [Fan.adj_iff] at a ⊢
  simp only [offset]
  omega

theorem offset_inj (x h : ℤ) : Function.Injective (offset x h) := by
  intro p q eq
  simp only [offset,Prod.mk.injEq] at eq
  exact Prod.ext (by omega) (by omega)

namespace Lane
variable (p : Lane d h x F G) (q : Lane d' h' x' G H)

/-- The intermediate anchor is supplied by the lower piece. -/
def joinPath (i : ℤ) :=
  if i ≤ d then p.path i else offset x h (q.path (i-d))

theorem below {i : ℤ} (le : i ≤ d) : p.joinPath q i = p.path i := ite_eq_left le

theorem above {i : ℤ} (le : d ≤ i) : p.joinPath q i = offset x h (q.path (i-d)) := by
  by_cases e : i=d
  · subst i
    rw [below p q le_rfl,p.finish,sub_self,q.start]
    simp [offset]
  exact ite_eq_right (by omega)

theorem separated {i j : ℤ} (il : 0 ≤ i) (ir : i ≤ d)
    (jl : 0 < j) (jr : j ≤ d') :
    p.path i ≠ offset x h (q.path j) := by
  intro e
  have yp := (p.band i il ir).2
  have yq := (q.band j jl.le jr).1
  have y : (p.path i).2 = h+(q.path j).2 := congrArg Prod.snd e
  obtain ⟨g,lt⟩ := q.bottom j jl jr (by omega)
  by_cases endpt : i=d
  · subst i
    rw [p.finish] at e
    have u : x = x+(q.path j).1 := congrArg Prod.fst e
    omega
  exact (p.top i il (by omega) (by omega)).1 g

def stack : Lane (d+d') (h+h') (x+x') F H where
  path := p.joinPath q
  up := add_pos p.up q.up
  span := add_pos p.span q.span
  start := by rw [p.below q p.span.le,p.start]
  finish := by
    rw [p.above q (by have := q.span; omega),show d+d'-d=d' by omega,q.finish]
    rfl
  unique := by
    intro i j il ir jl jr eq
    by_cases u : i ≤ d
    · rw [p.below q u] at eq
      by_cases v : j ≤ d
      · rw [p.below q v] at eq
        exact p.unique i j il u jl v eq
      rw [p.above q (by omega)] at eq
      exact False.elim (p.separated q il u (by omega) (by omega) eq)
    rw [p.above q (by omega)] at eq
    by_cases v : j ≤ d
    · rw [p.below q v] at eq
      exact False.elim (p.separated q jl v (by omega) (by omega) eq.symm)
    rw [p.above q (by omega)] at eq
    have := q.unique (i-d) (j-d) (by omega) (by omega) (by omega) (by omega)
      (offset_inj x h eq)
    omega
  step := by
    intro i il ir
    by_cases a : i < d
    · rw [p.below q a.le,p.below q (by omega)]
      exact p.step i il a
    rw [p.above q (by omega),p.above q (by omega),show i+1-d=i-d+1 by omega]
    exact offset_adj x h (q.step _ (by omega) (by omega))
  band := by
    intro i il ir
    by_cases a : i ≤ d
    · rw [p.below q a]
      have := p.band i il a
      have := q.up
      omega
    rw [p.above q (by omega)]
    have := q.band (i-d) (by omega) (by omega)
    have := p.up
    simp only [offset]
    omega
  bottom := by
    intro i il ir eq
    by_cases a : i ≤ d
    · rw [p.below q a] at eq ⊢
      exact p.bottom i il a eq
    rw [p.above q (by omega)] at eq
    have := q.band (i-d) (by omega) (by omega)
    have := p.up
    simp only [offset] at eq
    omega
  top := by
    intro i il ir eq
    by_cases a : i ≤ d
    · rw [p.below q a] at eq
      have := p.band i il a
      have := q.up
      omega
    rw [p.above q (by omega)] at eq ⊢
    simp only [offset] at eq ⊢
    obtain ⟨g,b⟩ := q.top (i-d) (by omega) (by omega) (by omega)
    exact ⟨g,by omega⟩

def renameShift {y : ℤ} (a : Lane d h x F G) (e : x=y) : Lane d h y F G := e ▸ a

theorem rename_path {y : ℤ} (a : Lane d h x F G) (e : x=y) :
    (a.renameShift e).path = a.path := by subst y; rfl

end Lane

/-- A lower arm and the opposite upper arm are on opposite sides of
the two anchors whenever their heights could agree. -/
theorem across (p : Lane d h x F G) (q : Lane e' h' x' J K)
    {i j : ℤ} (il : 0 ≤ i) (ir : i ≤ d) (jl : 0 < j) (jr : j ≤ e') :
    p.path i ≠ reflect (offset (-x) h (q.path j)) := by
  intro eq
  have yp := (p.band i il ir).2
  have yq := (q.band j jl.le jr).1
  have y : (p.path i).2 = h+(q.path j).2 := congrArg Prod.snd eq
  have u : (p.path i).1 = 1-(-x+(q.path j).1) := congrArg Prod.fst eq
  have a := (q.bottom j jl jr (by omega)).2
  by_cases b : i=d
  · rw [b,p.finish] at u
    dsimp only at u
    omega
  have := (p.top i il (by omega) (by omega)).2
  omega

def Layer.stack (p : Layer d e h x F I G J) (q : Layer d' e' h' x' G J H K) :
    Layer (d+d') (e+e') (h+h') (x+x') F I H K where
  left := p.left.stack q.left
  right := (p.right.stack q.right).renameShift (by omega)
  apart := by
    intro i j il ir jl jr
    rw [Lane.rename_path]
    change p.left.joinPath q.left i ≠ reflect (p.right.joinPath q.right j)
    by_cases a : i ≤ d
    · rw [p.left.below q.left a]
      by_cases b : j ≤ e
      · rw [p.right.below q.right b]
        exact p.apart i j il a jl b
      rw [p.right.above q.right (by omega)]
      exact across _ _ il a (by omega) (by omega)
    rw [p.left.above q.left (by omega)]
    by_cases b : j ≤ e
    · rw [p.right.below q.right b]
      intro eq
      have t := across p.right q.left (j := i-d) jl b (by omega) (by omega)
      rw [neg_neg] at t
      apply t
      rw [eq,reflect_twice]
    rw [p.right.above q.right (by omega)]
    intro eq
    apply q.apart (i-d) (j-e) (by omega) (by omega) (by omega) (by omega)
    simp only [offset,reflect,Prod.mk.injEq] at eq
    apply Prod.ext <;> simp only [reflect] <;> omega

end SquareFold.Rung
