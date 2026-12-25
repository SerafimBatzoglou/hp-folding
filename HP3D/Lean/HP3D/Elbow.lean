module

public import HP3D.Intervals

/-! An unresolved gap can share its ladder with a positive neighbor.
When the neighbor is a single P, its H ends at an explicitly known
tip and the single P occupies the vacated station. -/
@[expose] public section
namespace HP3D.Lower
open Grid FccHP Finset

structure Elbow (x u y a b d : Cell) : Prop where
  pair : Ports a b d
  enter : Step x a
  exit : Step b y
  left : Step x u
  right : Step u y
  toMid : Step a u
  fromMid : Step u b
  different : x ≠ y
  clearX : x ∉ lanes a b d
  clearY : y ∉ lanes a b d
  clearU : u ∉ lanes a b d

namespace Elbow

variable {x u y a b d : Cell} (e : Elbow x u y a b d)
include e

theorem flip : Elbow y u x b a d := by
  have s : lanes b a d = lanes a b d := Set.union_comm ..
  exact ⟨e.pair.flip,e.exit.symm,e.enter.symm,e.right.symm,e.left.symm,
    e.fromMid.symm,e.toMid.symm,e.different.symm,by rw [s]; exact e.clearY,
    by rw [s]; exact e.clearX,by rw [s]; exact e.clearU⟩

theorem toTip (n : ℕ) (h : 0 < n) :
    Placed [n] (insert x (lanes a b d)) x b 4 {site x,site b} := by
  have g := (Wire.edge e.enter (step_ne e.enter)).append (e.pair.connect n h) (by
    rintro z (rfl|t) hz
    · exact (e.clearX hz).elim
    exact t)
  apply endpoints
  rw [show span [n] = 1+n by simp [span,body,add_comm]]
  refine g.mono ?_ le_rfl
  rintro z ((rfl|t)|w)
  · exact .inl rfl
  · rw [Set.mem_singleton_iff.mp t]
    exact .inr (.inl ⟨0,ray_zero ..⟩)
  exact .inr w

theorem fromTip (n : ℕ) (h : 0 < n) :
    Placed [n] (insert y (lanes a b d)) a y 4 {site a,site y} := by
  have g := (e.pair.connect n h).append (Wire.edge e.exit (step_ne e.exit)) (by
    rintro z hz (t|r)
    · exact t
    rw [Set.mem_singleton_iff.mp r] at hz
    exact (e.clearY hz).elim)
  apply endpoints
  rw [show span [n] = n+1 by simp [span,body]]
  refine g.mono ?_ le_rfl
  rintro z (w|t|r)
  · exact .inr w
  · rw [t]
    exact .inr (.inr ⟨0,ray_zero ..⟩)
  exact .inl (Set.mem_singleton_iff.mp r)

omit e in
def saved (a b : Cell) (m n : ℕ) : Finset Site :=
  if n = 1 then {site b} else if m = 1 then {site a} else ∅

theorem repair (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    Placed [m,n] (insert x (insert u (insert y (lanes a b d)))) x y 10
      ({site x,site y} ∪ saved a b m n) := by
  by_cases sn : n = 1
  · subst n
    have ne : b ≠ y := step_ne e.exit
    have v : Placed [1] (insert b (insert y {u})) b y 2 {site b,site y} :=
      endpoints _ (via e.fromMid.symm e.right ne)
    have g := (e.toTip m hm).append v (by
      rintro z t (eq|rfl|r)
      · exact eq
      · exact False.elim (t.elim (Ne.symm e.different) e.clearY)
      rw [Set.mem_singleton_iff.mp r] at t
      exact False.elim (t.elim (step_ne e.left).symm e.clearU))
    refine g.mono ?_ (by decide) ?_
    · have : b ∈ lanes a b d := .inr ⟨0,ray_zero ..⟩
      intro z
      simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
      grind
    intro z; simp [saved]; tauto
  by_cases sm : m = 1
  · subst m
    have v : Placed [1] (insert x (insert a {u})) x a 2 {site x,site a} :=
      endpoints _ (via e.left e.toMid.symm (step_ne e.enter))
    have g := v.append (e.fromTip n hn) (by
      rintro z (rfl|eq|r) t
      · exact False.elim (t.elim e.different e.clearX)
      · exact eq
      rw [Set.mem_singleton_iff.mp r] at t
      exact False.elim (t.elim (step_ne e.right) e.clearU))
    refine g.mono ?_ (by decide) ?_
    · have : a ∈ lanes a b d := .inl ⟨0,ray_zero ..⟩
      intro z
      simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
      grind
    intro z; simp [saved,sn]; tauto
  have g := e.pair.long e.enter e.exit e.different e.clearX e.clearY (m+n+1) (by omega)
  rw [show m+n+1+1 = span [m,n] by simp [span,body]; omega] at g
  refine (endpoints _ g).mono ?_ (by decide) ?_
  · exact Set.insert_subset_insert (Set.subset_insert _ _)
  simp [saved,sn,sm]

end Elbow
end HP3D.Lower
