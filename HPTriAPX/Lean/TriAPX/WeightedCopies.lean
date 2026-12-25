module
public import TriAPX.CopyRecover

/-! Create all the weighted copies in one formula. Only the
unreplicated source formulas are supplied as data. -/
@[expose] public section
namespace TriAPX
open Finset

structure Batch (t : ℕ) where
  pos : 0 < t
  v : Fin t → ℕ
  m : Fin t → ℕ
  F : ∀ i, Formula (v i) (m i)
  live : ∀ i, 0 < m i
  sorted : ∀ i, (F i).Sorted

namespace Batch
variable (W : Weights) (B : Batch W.t)

def replicate : FormulaCopies W.t := ⟨B.v,B.m,W.copies B.m,B.F⟩

theorem populated : 1 ≤ (B.replicate W).rows.size := by
  let i : Fin W.t := ⟨0,B.pos⟩
  rw [CopyIndex.count]
  exact (Nat.mul_pos (W.copiesPos B.m B.live i) (B.live i)).trans_le
    (single_le_sum (f := fun j => W.copies B.m j*B.m j) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem balanced : W.Balanced (B.replicate W).rows.level (∏ i, B.m i) :=
  fun i => ((B.replicate W).rows.fiber i).trans (W.population B.m i)

theorem ordered : (B.replicate W).all.Sorted := (B.replicate W).sorted B.sorted

theorem bounded {d : ℕ} (h : ∀ i, (B.F i).Bounded d) : (B.replicate W).all.Bounded d :=
  (B.replicate W).bounded (h ⟨0,B.pos⟩).1 h

end Batch
end TriAPX
