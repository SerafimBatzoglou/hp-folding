module

public import SquareHP.GateLines
public import SquareHP.Components
public import SquareHP.Signed
public import SquareHP.MobileTime

/-! Localize a path from any occupied face near the central origin to
    the assigned corner face, including the negative-axis offsets. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan.Cluster.Placement
open Quadrant
variable {P : Plan} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {h : Program.Block 10} {j : ℕ} {C : P.Cluster f low h j}
  {D : Signs → Box} {e : Signs ≃ Signs} (U : C.Placement D e)
include U

theorem to_corner (S : P.Scaled) (a : Signs) {p : Site} (m : p ∈ (C.cell a).region)
    (near : supDist (P.origin f 10 j) p ≤ P.cut 10 j) :
    Reach (fun y => y ∈ (C.cell a).region ∧ FaceArea (P.origin f 10 j) (P.reading j) y)
      p (cornerFace (P.origin f 10 j) (P.reading j) (e a)) := by
  obtain ⟨pos,_,wide⟩ := S.active_bounds h C.valid
  have big := (S.reading_bounds C.valid).2.2.1
  have upper : P.reading j ≤ (P.z 10 j:ℤ)-10*P.cut 10 j := by unfold reading; omega
  obtain ⟨g,G,X,Y⟩ := clean_gate (U.sign a) (U.slices a) wide
  have gs := G.sq pos wide
  have mg := (U.clear a gs).2.2
  have area := G.trapped big (U.narrow a mg) (by simp [UpTo,oriented])
  obtain ⟨q,A,r⟩ := stopped ((C.cell a).face_connected m mg) (G.before pos near)
  have move := A.relax (V := fun y =>
      y ∈ (C.cell a).region ∧ FaceArea (P.origin f 10 j) (P.reading j) y)
    (fun y z => ⟨z.1,G.trapped big (U.narrow a z.1) z.2⟩)
  have straight := Scan.Good.connect (p := q) (q := g) X Y move.last.1 mg move.last.2 area r
  obtain ⟨sq,fin⟩ := corner_in pos big upper (e a) (P.origin f 10 j)
  exact move.trans (straight.trans (gs.path sq area fin (fun _ u => (U.clear a u).2.2)))

end SquareHP.Rails.Size.Plan.Cluster.Placement
