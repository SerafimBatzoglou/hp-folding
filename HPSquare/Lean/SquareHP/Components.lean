module

public import SquareHP.RimJumps

/-! Test a component with its indicator. Its boundary jumps can only
    occur on the original contour, so they use every edge of it. -/
@[expose] public section
namespace SquareHP.Flux

theorem left_adj {x y : Site} (a : Adj x y) : Adj (left x y) (left y x) := by
  have e : y = east x ∨ y = north x ∨ y = west x ∨ y = south x := by
    have := unit_cases a
    simp only [east,north,west,south,Prod.ext_iff]
    omega
  have hx : ¬ x.1 < x.1-1 := by omega
  have hy : ¬ x.2 < x.2-1 := by omega
  rcases e with rfl|rfl|rfl|rfl <;>
    simp [Adj,left,east,north,west,south,dirs,hx,hy,Prod.ext_iff]

end SquareHP.Flux

namespace SquareHP.Rails.Size.Program.Cell
open Flux
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word} (C : B.Cell f)
  {x y p q : Site}

noncomputable def flag (p z : Site) : ℤ := by
  classical
  exact if Reach (· ∈ C.region) p z then 1 else 0

theorem flag_ne : C.flag p q ≠ 0 ↔ Reach (· ∈ C.region) p q := by
  classical
  simp [flag]

theorem flag_vanish (p : Site) : Vanish (C.flag p) := by
  obtain ⟨L,h⟩ := C.vanishes
  refine ⟨L,fun z a => ?_⟩
  by_contra ne
  exact (C.flag_ne.mp ne).last (h z a)

theorem flag_boundary (a : Adj x y) (nz : jump (C.flag p) x y ≠ 0) :
    (Reach (· ∈ C.region) p (left x y) ∧ left y x ∉ C.region) ∨
    (Reach (· ∈ C.region) p (left y x) ∧ left x y ∉ C.region) := by
  classical
  have e := left_adj a
  simp only [jump,flag] at nz
  split_ifs at nz
  · exact False.elim (nz rfl)
  · rename_i r n
    exact .inl ⟨r,fun u => n (r.step e u)⟩
  · rename_i n r
    exact .inr ⟨r,fun u => n (r.step (adj_symm e) u)⟩
  · exact False.elim (nz rfl)

theorem flag_support (p : Site) : C.OnContour (C.flag p) := by
  intro u v a h
  apply C.edge_support a
  rw [jump,ne_eq,sub_eq_zero]
  rcases C.flag_boundary a h with ⟨r,n⟩|⟨r,n⟩
  · exact fun eq => n (show C.value (left v u) ≠ 0 from eq ▸
      (show C.value (left u v) ≠ 0 from r.last))
  · exact fun eq => n (show C.value (left u v) ≠ 0 from eq.symm ▸
      (show C.value (left v u) ≠ 0 from r.last))

theorem reaches_edge (m : p ∈ C.region) (e : C.Incident x y) :
    (Reach (· ∈ C.region) p (left x y) ∧ left y x ∉ C.region) ∨
    (Reach (· ∈ C.region) p (left y x) ∧ left x y ∉ C.region) :=
  C.flag_boundary e.1 (C.all_jumps (C.flag_support p) (C.flag_vanish p)
    (C.flag_ne.mpr (Reach.here m)) e)

theorem face_connected (m : p ∈ C.region) (n : q ∈ C.region) :
    Reach (· ∈ C.region) p q := by
  obtain ⟨r,h⟩ := C.vanishes.cross_right (show C.value p ≠ 0 from m)
  have a : Adj (r,p.2) (r,p.2+1) := by simp [Adj,dirs,Prod.mk_sub_mk]
  have e : C.Incident (r,p.2) (r,p.2+1) := ⟨a,C.edge_support a h⟩
  rcases C.reaches_edge m e with ⟨u,w⟩|⟨u,w⟩ <;> rcases C.reaches_edge n e with ⟨v,z⟩|⟨v,z⟩
  · exact u.trans v.symm
  · exact False.elim (w v.last)
  · exact False.elim (w v.last)
  · exact u.trans v.symm

end SquareHP.Rails.Size.Program.Cell
