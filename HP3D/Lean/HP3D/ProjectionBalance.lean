module

public import HP3D.ProjectionEnds

/-! The endpoints agree at every six-symbol overlap. No reliance on the minimization algorithm. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

namespace Batch

namespace Quotient
open Mask

def uniform := fixed 6 0 (combine allBits allBits) starts

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem verified : uniform := by decide +kernel

theorem overlap (e f : History.Edge) (h : ∀ j : Fin 6, e.val.1 j.succ = f.val.1 j.castSucc) :
    head (image e) = tail (image f) := by
  let p := fun j : ℕ => f.val.1 ⟨j%7,by omega⟩
  have t (k : ℕ) (u : k < 7) : p k = f.val.1 ⟨k,u⟩ := by simp [p,Nat.mod_eq_of_lt u]
  have g (k : ℕ) (u : k+1 < 6) : arc (p k) (p (k+1)) := by
    rw [t k (by omega),t (k+1) (by omega)]
    exact f.property ⟨k,by omega⟩
  have a : (combine allBits allBits).testBit (size+chooseRow e) := by
    rw [second,active]; exact (encodes e).1
  have b : (combine allBits allBits).testBit (chooseRow f) := by
    rw [first _ _ (encodes f).1,active]; exact (encodes f).1
  funext c
  rw [← head_eq,← tail_eq]
  refine equal verified p (fun _ => List.mem_finRange _) g a b ?_ ?_ c
  · intro j v
    rw [zero_add,t j (by omega)]
    have q := at_head e ⟨j,v⟩
    rw [h] at q
    exact q
  intro j v
  rw [zero_add,t j (by omega)]
  exact at_tail f ⟨j,v⟩

theorem next_image (a : Gaps) (i : ℕ) :
    tail (image (History.window a (i+1))) = head (image (History.window a i)) := by
  apply Eq.symm
  apply overlap
  intro j
  simp only [History.window,Fin.val_castSucc,Fin.val_succ]
  rw [show i+(j.val+1) = i+1+j.val by omega]

end Quotient

end Batch
end Local
end
end HP3D.Profile
