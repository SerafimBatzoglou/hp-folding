module

public import FccHP.SourceProblem

/-! The encoded constant-factor solution is accepted with exactly its original objective value. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

open Threshold
variable {P : Problem} (A : Algorithm P)

namespace Algorithm
theorem initial (h : P.valid u) : Format.admitted (A.input u) ∧
    ∀ y, (A.input u).obj.circuit.accept y = true →
      P.mode.near A.b ((A.input u).obj.value (A.input u).baseline) ((A.input u).obj.value y) := by
  obtain ⟨v,hv,factor⟩ := A.baseline u h
  have pad_ok : unpack (t := A.cap u+1) (A.input u).baseline = A.solve u :=
    unpack_pad (A.bound u h _ _ hv)
  have e := (A.exact u (A.input u).baseline v).mp (by rwa [pad_ok])
  refine ⟨⟨Nat.succ_pos _,e.1⟩,?_⟩
  intro y ok
  rw [e.2]
  exact factor _ _ ((A.exact u y _).mpr ⟨ok,rfl⟩)

noncomputable def source (h : P.valid u) : Format.Source :=
  ⟨A.input u,(A.initial h).1⟩

theorem guaranteed (h : P.valid u) : (A.source h).guarantee A.b :=
  (A.initial h).2

def restore (k : ℕ) (a : Data) :=
  match Format.get (k+1) a with
  | none => []
  | some w => unpack w

theorem sound (h : P.valid u) (a : Data) (v : ℕ)
    (e : (A.source h).value a = some v) :
    P.value (u,restore (A.cap u) a) = some v := by
  obtain ⟨w,rfl,g,y⟩ := ((A.source h).value_iff _ _).mp e
  have z : Format.get (A.cap u+1) (List.ofFn w) = some w := Format.get_ofFn _
  rw [restore,z]
  exact (A.exact _ _ _).mpr ⟨g,y⟩

theorem complete (h : P.valid u) (a : Data) (v : ℕ) (e : P.value (u,a) = some v) :
    ∃ c, (A.source h).value c = some v ∧ restore (A.cap u) c = a := by
  let w := pad (A.cap u) a
  have eq : unpack w = a := unpack_pad (A.bound u h _ _ e)
  have p := (A.exact u w v).mp (by rwa [eq])
  refine ⟨List.ofFn w,((A.source h).value_iff _ _).mpr ⟨w,rfl,p⟩,?_⟩
  rw [restore,Format.get_ofFn]
  exact eq

end Algorithm

end FccHP.Source
