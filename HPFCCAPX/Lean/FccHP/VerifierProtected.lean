module

public import FccHP.VerifierCombine

/-! Every verifier circuit now gives an exact graph and an amplified tester for the protected predicate. -/
@[expose] public section
namespace FccHP.Verifier
open Iterate Protect
variable {V I X Y : Type} {n t N : ℕ}

namespace Circuit
variable (C : Circuit t n)

def extend (w : Bits t) : Vertex t n → Bool :=
  Sum.elim (C.state w) (Sum.elim (table (prime t) w) (send w))

theorem image (pos : 0 < t) (c : Bits (length t)) :
    (network C).image c ↔ recognize C.accept c = true := by
  rw [recognized pos]
  constructor
  · rintro ⟨a,r,h⟩
    obtain ⟨g,_,q⟩ := (separate C a).mp h
    exact ⟨a ∘ input,C.extract (a ∘ Verifier.gate) g,q.symm.trans r⟩
  rintro ⟨w,ok,rfl⟩
  exact ⟨C.extend w,rfl,(separate C _).mpr ⟨C.eval_ok w ok,rfl,rfl⟩⟩

def source := (network C).system

theorem exact_source (pos : 0 < t) : Exact C.source (valid C.accept) :=
  (network C).present (length_pos t) (fun c => recognize C.accept c = true) (C.image pos)

def tests (L : ℕ) := C.source.amplified L

theorem tester (pos : 0 < t) (big : Compare.target 16 ≤ N) :
    Tester (C.tests N).checks (C.tests N).inputs C.accept N :=
  (C.exact_source pos).tester pos big

end Circuit
end FccHP.Verifier
