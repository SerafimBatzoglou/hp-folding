module

public import FccHP.RecoverCostCertified

/-! Recover the original source witness. All access to the circuit and word is regenerated from the ordinary instance. -/
@[expose] public section
namespace FccHP.RecoverCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex)
variable {S X : Type} {src a b : S → Data} {i j k n : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {P : Source.Problem} {A : Source.Algorithm P}

variable (A : Source.Algorithm P) (v : 1 < R)

abbrev Samples (P : Source.Problem) := {x : Data × Data // P.valid x.1}

theorem resp (u : OnSteps A.lower v) :
    Output (fun s : Samples P => frame s.val) (fun s => A.solutionMap v s.val.1 s.val.2) := by
  let z := fun s : Samples P => A.source s.property
  let src := fun s : Samples P => frame s.val
  obtain ⟨p,w⟩ := split (fun s : Samples P => s.val)
  have e (s : Samples P) : Format.validate (A.input s.val.1).pack = some (z s) :=
    (Format.validate_iff _ _).mpr rfl
  have b : Output src (fun s => (z s).val.pack) := p.apply (Keep.source A)
  obtain ⟨f,c,g⟩ := PolyCost.encoder A v
  have d : Output src (fun s => Format.letters ((z s).target A.lower v)) := by
    refine (p.apply c).congr ?_
    intro s
    rw [g _ s.property,Source.Algorithm.instanceMap,Format.instanceMap,e]
  refine ((allStrings u z b d w).apply ⟨Stream.restore⟩).congr ?_
  intro s
  have r := Stream.final_pass A v s.property s.val.2
  rw [Format.solutionMap,e] at r
  exact r

theorem realize (u : OnSteps A.lower v) : Nonempty (Stream.Realization A v) := by
  obtain ⟨f,⟨w⟩,e⟩ := PolyCost.encoder A v
  obtain ⟨g,⟨m⟩,q⟩ := resp A v u
  obtain ⟨t⟩ := framed
  exact ⟨⟨f,_,w,t.comp m,fun a h => ⟨e a h,fun b => q ⟨(a,b),h⟩⟩⟩⟩

theorem machines (u : R < A.b → OnSteps A.lower v) : Nonempty (Stream.Realization A v) := by
  by_cases q : (A.b:ℚ) ≤ R
  · exact ⟨Stream.baseline A v q⟩
  exact realize A v (u (not_le.mp q))
end FccHP.RecoverCost
