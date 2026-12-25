module

public import HP3D.StripFlexInterior
public import HP3D.StripBurstMatch

/-! Packing a consecutive pair into a positive flag at any prescribed position in the history. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Burst

open Burst.Lane

theorem wordAdd (i j v : ℕ) : word (i+j) v = word i (v/2^j) ++ word j v := by
  induction j generalizing v with
  | zero => simp [word]
  | succ j ih =>
    rw [← Nat.add_assoc,word,ih,word,List.append_assoc,Nat.div_div_eq_div_mul,
      pow_succ' 2 j]

theorem past {h : Tape} {n : ℕ} (l : n ≤ h.n) : ∃ b, h.flags = b ++ word n h.v := by
  unfold Tape.flags
  exact ⟨_,(congrArg (fun m => word m h.v) (Nat.sub_add_cancel l)).symm.trans
    (wordAdd (h.n-n) n h.v)⟩

def left (v j : ℕ) := decide (v/2^j/2%2=1)
def right (v j : ℕ) := decide (v/2^j%2=1)
def front (v i j : ℕ) := word i (v/2^j/2/2)
def packedPair (v i j : ℕ) :=
  (v/2^j/2/2%2^i*2+1)*2^j + v%2^j

theorem separate (v i j : ℕ) :
    word (i+2+j) v = front v i j ++ left v j :: right v j :: word j v := by
  rw [wordAdd,word,word]
  simp [front,left,right]

theorem pairCode (v i j : ℕ) :
    code (front v i j ++ true :: word j v) = packedPair v i j := by
  rw [code_append,Burst.code]
  simp only [front,read_word,List.length_cons,size_word,ite_true,packedPair,pow_succ']
  ring

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
