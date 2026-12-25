module

public import CubicHP.StackEquivalence

/-! Source routines available on any promised inputs, including feasibility-gated value calls. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin BinarySource Computability Polynomial

namespace Fast
variable {U R V W : Type} {k : U → R} {x : U → Tape}
  {v : U → V} {a : V → Tape} {b : W → Tape} {f : V → W}

theorem call (h : Fast k x (fun u => a (v u))) (g : Poly a b f) :
    Fast k x (fun u => b (f (v u))) := by
  apply h.trans
  obtain ⟨p,e⟩ := of_poly (fun _ => ()) g
  obtain ⟨P,t⟩ := e ()
  exact ⟨p,fun _ => ⟨P,fun u _ => t (v u) rfl⟩⟩

/-- Arbitrary computable processing of the request costs a constant
    for each fixed request. The program remains uniform. -/
theorem parameter {a : R → Tape} {g : R → W} (h : Fast k x (fun u => a (k u)))
    (c : Computes a b g) : Fast k x (fun u => b (g (k u))) :=
  h.trans ((of_computes c).pull k)

end Fast

section Source
variable {T : Task} (A : T.Approximation)
variable {U R : Type} {k : U → R} {x : U → Tape} {i : U → T.Input} {v : U → Candidate}

theorem seed (h : Fast k x (fun u => T.enc (i u))) :
    Fast k x (fun u => binary (A.seed (i u))) := h.call A.time

include A in
theorem feasible (h : Fast k x (fun u => T.enc (i u))) (g : Fast k x (fun u => binary (v u))) :
    Fast k x (fun u => [T.feasible (i u).val (v u)]) :=
  Fast.call (v := fun u => (i u,v u)) (h.pair g) A.test

include A in
theorem value (h : Fast k x (fun u => T.enc (i u))) (g : Fast k x (fun u => binary (v u)))
    (e : ∀ u, T.feasible (i u).val (v u) = true) :
    Fast k x (fun u => encodeNat (T.value (i u).val (v u))) :=
  Fast.call (v := fun u => (⟨(i u,v u),e u⟩ : T.Feasible)) (h.pair g) A.score

theorem seedValue (h : Fast k x (fun u => T.enc (i u))) :
    Fast k x (fun u => encodeNat (T.value (i u).val (A.seed (i u)))) :=
  value A h (seed A h) (fun u => (A.good (i u)).1)

def safe (T : Task) (i : T.Input) (v : Candidate) :=
  if T.feasible i.val v then T.value i.val v else 0

include A in
theorem safeValue (h : Fast k x (fun u => T.enc (i u))) (g : Fast k x (fun u => binary (v u))) :
    Fast k x (fun u => encodeNat (safe T (i u) (v u))) := by
  apply (feasible A h g).branch
  · let S := {u // T.feasible (i u).val (v u) = true}
    have y := value A (i := i ∘ (Subtype.val : S → U)) (v := v ∘ (Subtype.val : S → U))
      (h.pull Subtype.val) (g.pull Subtype.val) (fun u => u.property)
    exact y.congr fun u => by simp [safe,u.property]
  · apply (Fast.const _ _ (encodeNat 0)).congr
    intro u
    simp [safe,u.property]

end Source

end CubicHP.Machine.Stack
