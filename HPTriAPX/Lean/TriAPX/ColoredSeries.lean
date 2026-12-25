module
public import TriAPX.ColoredBudget

/-! Reading the level and local residue from block lengths on the
actual backbone, including reversed occurrences of local disks. -/
@[expose] public section
namespace TriAPX

def Coloring.palette {n : ℕ} (C : Coloring n) : DiskPalette := ⟨C.t*C.p,C.paint⟩

namespace DiskLabels.Series
variable {α : Type} [Fintype α] {D : DiskLabels} {B : Triples α}
  (S : D.Series B) (h : Fin D.levels)

theorem painted (C : Coloring (S.count h)) (e : D.palette = C.palette) :
    (S.level h).Painted C := by
  intro i j a u b v g
  obtain ⟨r,rfl⟩ := ((S.disk h i).root_iff (S.entry h i)).mp u
  obtain ⟨s,rfl⟩ := ((S.disk h j).root_iff (S.entry h j)).mp v
  erw [S.size h i r,S.size h j s] at g
  have m : D.label h i.val r.1 = D.label h j.val s.1 := by omega
  have t := (D.splitColor m).2.1
  rw [e] at t
  exact t

end DiskLabels.Series

namespace Patch.Single
variable (A : Single) {t p d : ℕ} (level : Fin A.n → Fin t) (pos : 0 < p)

def colors := A.F.colors A.book.slot level pos

theorem perLevel (bound : A.F.Bounded d) (ind : A.F.Independent level)
    (e : A.palette = (A.colors level pos).palette) (f : Fold A.word) (j : Fin t) :
    (failures A.F (A.decode f) ∩ fiberAt level j).card*p ≤
      (82*(ceiling A.word-f.score)*p+968*(fiberAt level j).card)*d := by
  have marks := A.U.allDisks.series.painted A.level (A.colors level pos) e
  have h := (A.clock.layout bound).colored A.book.slot (fun _ => rfl) level ind pos marks f j
  have u : deficit f = 2*(ceiling A.word-f.score) :=
    A.U.valid.host.loss (A.P.inventory A.U A.count).even f
  apply le_trans h
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  exact (congrArg (41 * ·) u).trans (Nat.mul_assoc 41 2 _).symm |>.le

end Patch.Single
end TriAPX
