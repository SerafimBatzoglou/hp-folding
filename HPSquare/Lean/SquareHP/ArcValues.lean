module

public import SquareHP.SidePath

/-! The two page values of the local field are constant along the
    strict interior of the arc and differ by one. -/
@[expose] public section
namespace SquareHP
open Flux

theorem interior_faces {o x y : Site} {r : ℤ} (a : Adj x y) (m : supDist o x < r) :
    FaceArea o r (left x y) ∧ FaceArea o r (left y x) := by
  have := unit_cases a
  unfold supDist at m
  unfold FaceArea left
  simp only [west,south]
  split_ifs <;> omega

namespace Fold.Crossing
variable {w : Word} {f : Fold w} {o : Site} {r : ℤ} {a b t : ℕ} {F : Site → ℤ}
  (C : f.Crossing o r a b F)
include C

theorem quiet {i : Idx w} (l : a < i.val) (u : i.val < b) : f.Quiet F i := by
  have e := C.inner _ l u
  rw [f.at_index] at e
  intro z h free
  obtain ⟨p,q⟩ := interior_faces h e
  rw [C.read _ _ h p q]
  have x : f.flow b (f.pos i) z = 0 := f.flow_free ⟨b,C.len⟩ i free
  have y : f.flow a (f.pos i) z = 0 := f.flow_free ⟨a,C.lt.trans C.len⟩ i free
  rw [x,y,sub_self]

theorem left_eq (l : a ≤ t) (u : t < b) : f.lhs F t = f.lhs F a := by
  induction t, l using Nat.le_induction with
  | base => rfl
  | succ n le ih =>
    have len := C.len
    let i : Idx w := ⟨n+1,by omega⟩
    have p := f.left_quiet (i := i)
      (show Internal i from ⟨Nat.succ_pos _,show n+1+1 < w.length by omega⟩)
      (C.quiet (show a < n+1 by omega) u)
    exact p.symm.trans (ih (by omega))

theorem difference (l : a < t) (u : t < b) : f.lhs F t - f.rhs F t = 1 := by
  have len := C.len
  have d := f.step_time (by omega : t+1 < w.length)
  obtain ⟨x,y⟩ := interior_faces d (C.inner t l u)
  have e := C.read _ _ d x y
  let i : Idx w := ⟨t,by omega⟩
  let j : Idx w := ⟨t+1,by omega⟩
  have flow (k : ℕ) (h : k < w.length) :
      f.flow k (f.atTime t) (f.atTime (t+1)) = if t < k then 1 else 0 := by
    have z := f.flow_forward ⟨k,h⟩ i j rfl
    rw [← f.at_index i,← f.at_index j] at z
    exact z
  rw [flow _ len,flow _ (C.lt.trans len),ite_eq_left u,ite_eq_right (not_lt.mpr l.le),sub_zero] at e
  exact e

theorem value (l : a < t) (u : t < b) (c : Bool) :
    F (f.sampleFace c t) = if c then f.lhs F a else f.lhs F a - 1 := by
  have x := C.left_eq l.le u
  have y := C.difference l u
  cases c
  · change f.rhs F t = f.lhs F a - 1
    omega
  · exact x

end Fold.Crossing
end SquareHP
