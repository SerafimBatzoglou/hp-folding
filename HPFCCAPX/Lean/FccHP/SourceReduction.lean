module

public import FccHP.SourceBaseline

/-! One word and decoder for every source algorithm and rational factor, without a supplied circuit family. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

open Threshold
variable {P : Problem} (A : Algorithm P)

namespace Algorithm
variable {R : ℚ} (r : 1 < R)

noncomputable def instanceMap (u : Data) :=
  Format.instanceMap A.lower r (A.input u).pack

noncomputable def solutionMap (u a : Data) :=
  restore (A.cap u) (Format.solutionMap A.lower r (A.input u).pack a)

theorem transfer (h : P.valid u) (a : Data) :
    ∃ v, P.value (u,A.solutionMap r u a) = some v ∧
      (Format.good (A.instanceMap r u) a (forward A.b A.lower R) →
        ∀ y z, P.value (u,y) = some z → P.mode.near R v z) := by
  obtain ⟨v,e,g⟩ := Format.transfer A.lower r (A.source h) (A.guaranteed h) a
  refine ⟨v,A.sound h _ _ e,?_⟩
  intro good y z valid
  obtain ⟨k,b,c⟩ := (Format.good_iff _ _ _).mp good
  obtain ⟨d,ok,_⟩ := A.complete h y z valid
  exact g k b c d z ok

theorem ratio (h : P.valid u) (a : Data)
    (p : Format.good (A.instanceMap r u) a (forward A.b A.lower R)) :
    P.good u (A.solutionMap r u a) R := by
  obtain ⟨v,e,g⟩ := A.transfer r h a
  exact ⟨v,e,g p⟩

theorem decoder_length (u a : Data) : (A.solutionMap r u a).length ≤ A.length.eval u.length := by
  unfold solutionMap restore
  split
  · exact Nat.zero_le _
  exact unpack_le _

end Algorithm

end FccHP.Source
