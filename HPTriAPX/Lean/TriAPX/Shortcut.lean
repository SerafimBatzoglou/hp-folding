module
public import TriAPX.ForcedDisk

/-! Traverse short backbone intervals and use real contact edges to
bypass long intervals. No bound on the bypassed lengths is needed. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {k : ℕ} {f : Fold w}

theorem Fold.distance (f : Fold w) {i j : Idx w} (h : i.val ≤ j.val) :
    gauge (f.pos j-f.pos i) ≤ (j.val : ℤ)-i.val := by
  by_cases eq : i.val = j.val
  · rw [Fin.ext eq]
    simp [gauge]
  have p : (prev j).val+1 = j.val := by simp [prev]; omega
  have a := gauge_dir (f.step _ _ p)
  have b := distance f (i := i) (j := prev j) (by omega)
  have c := gauge_triangle (f.pos j) (f.pos (prev j)) (f.pos i)
  omega
termination_by j.val
decreasing_by omega

namespace GuardPair
variable (A : GuardPair w k)
def cost (l : ℕ) : ℤ := (A.front.hi : ℤ)-l+1

theorem shortcut {a : Edge w} (ha : A.Link f a)
    {i : Idx w} {l : ℕ} (lo : l ≤ i.val) (hi : i.val ≤ A.front.lo)
    {p : Site} {t : ℤ} (nearby : gauge (f.pos i-p) ≤ t) :
    gauge (f.pos a.2-p) ≤ t+A.cost l := by
  have h := ((f.mem_contacts (i := a.1) (j := a.2)).mp (f.scanned ha.scan).1).2.2.1
  have u := gauge_dir h
  have v := f.distance (hi.trans ha.first.1)
  have := ha.first.2
  have := gauge_triangle (f.pos a.2) (f.pos a.1) (f.pos i)
  have := gauge_triangle (f.pos a.2) (f.pos i) p
  unfold cost
  omega

end GuardPair

theorem ContactPair.exit (P : ContactPair f) : f.pos P.a.2 ∈ P.circuit.rim := by
  rw [P.rim_eq]
  exact mem_image_of_mem _ (mem_union_right _
    (mem_Icc.mpr ⟨min_le_left _ _,le_max_left _ _⟩))

namespace Frame
variable {U : Frame w k} {P : ContactPair f} (h : U.Captured P)
include h

theorem Captured.patch {T : GuardPair w k}
    (left : U.A.rear.hi < T.rear.lo) (right : T.rear.hi < U.B.rear.lo)
    {a : Edge w} (t : T.Link f a) : f.pos a.2 ∈ P.circuit.rim := by
  have lo : P.a.2 ≤ a.2 := (h.first.second.2.trans_lt (left.trans_le t.second.1)).le
  have hi : a.2 ≤ P.b.2 := (t.second.2.trans_lt (right.trans_le h.second.second.1)).le
  rw [P.rim_eq]
  exact mem_image_of_mem _ (mem_union_right _
    (mem_Icc.mpr ⟨(min_le_left _ _).trans lo,hi.trans (le_max_right _ _)⟩))

end Frame
end TriAPX
