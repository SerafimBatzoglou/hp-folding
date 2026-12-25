module

public import CubicHP.Torus
import Mathlib.Tactic.FinCases

/-! Explicit spanning tree of the adjacency graph on V faces
    after contracting each U face to its AC neighbor. -/
@[expose] public section
namespace CubicHP.Patch

theorem propagate {α : Type} (f : Fin 33 → α)
    (h : ∀ i : Fin 33, i.val < 27 → f i = f (viaab i) ∧ f i = f (viabc i)) :
    ∀ i, f 0 = f i := by
  have f0 : f 0 = f 0 := rfl
  have f25 : f 0 = f 25 := f0.trans (h 0 (by decide)).1
  have f4 : f 0 = f 4 := f0.trans (h 0 (by decide)).2
  have f1 : f 0 = f 1 := f0.trans (h 1 (by decide)).1.symm
  have f2 : f 0 = f 2 := f1.trans (h 1 (by decide)).2
  have f7 : f 0 = f 7 := f2.trans (h 2 (by decide)).1
  have f32 : f 0 = f 32 := f2.trans (h 2 (by decide)).2
  have f3 : f 0 = f 3 := f7.trans (h 3 (by decide)).2.symm
  have f22 : f 0 = f 22 := f3.trans (h 3 (by decide)).1
  have f28 : f 0 = f 28 := f4.trans (h 4 (by decide)).1
  have f5 : f 0 = f 5 := f4.trans (h 4 (by decide)).2
  have f29 : f 0 = f 29 := f5.trans (h 5 (by decide)).1
  have f6 : f 0 = f 6 := f2.trans (h 6 (by decide)).1.symm
  have f8 : f 0 = f 8 := f7.trans (h 7 (by decide)).2
  have f12 : f 0 = f 12 := f8.trans (h 8 (by decide)).1
  have f9 : f 0 = f 9 := f28.trans (h 9 (by decide)).2.symm
  have f13 : f 0 = f 13 := f9.trans (h 9 (by decide)).1
  have f10 : f 0 = f 10 := f5.trans (h 10 (by decide)).1.symm
  have f11 : f 0 = f 11 := f8.trans (h 11 (by decide)).1.symm
  have f15 : f 0 = f 15 := f11.trans (h 11 (by decide)).2
  have f17 : f 0 = f 17 := f13.trans (h 13 (by decide)).1
  have f14 : f 0 = f 14 := f13.trans (h 13 (by decide)).2
  have f19 : f 0 = f 19 := f14.trans (h 14 (by decide)).1
  have f30 : f 0 = f 30 := f15.trans (h 15 (by decide)).1
  have f16 : f 0 = f 16 := f15.trans (h 15 (by decide)).2
  have f31 : f 0 = f 31 := f16.trans (h 16 (by decide)).1
  have f18 : f 0 = f 18 := f14.trans (h 18 (by decide)).1.symm
  have f26 : f 0 = f 26 := f18.trans (h 18 (by decide)).2
  have f20 : f 0 = f 20 := f19.trans (h 19 (by decide)).2
  have f24 : f 0 = f 24 := f20.trans (h 20 (by decide)).1
  have f21 : f 0 = f 21 := f16.trans (h 21 (by decide)).1.symm
  have f27 : f 0 = f 27 := f22.trans (h 22 (by decide)).1
  have f23 : f 0 = f 23 := f20.trans (h 23 (by decide)).1.symm
  intro i
  fin_cases i
  · exact f0
  · exact f1
  · exact f2
  · exact f3
  · exact f4
  · exact f5
  · exact f6
  · exact f7
  · exact f8
  · exact f9
  · exact f10
  · exact f11
  · exact f12
  · exact f13
  · exact f14
  · exact f15
  · exact f16
  · exact f17
  · exact f18
  · exact f19
  · exact f20
  · exact f21
  · exact f22
  · exact f23
  · exact f24
  · exact f25
  · exact f26
  · exact f27
  · exact f28
  · exact f29
  · exact f30
  · exact f31
  · exact f32

end CubicHP.Patch
