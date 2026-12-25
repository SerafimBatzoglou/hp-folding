module

public import HP3D.CompactScanCheck
public import HP3D.CompactDual

/-! All fifteen deviations and seven run resources projected from the original arcs. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

def terms : ℕ → Dual.Form
  | 0 => [(1,4)]
  | 1 => [(1,27),(1,3),(-1,2),(-1,4)]
  | 2 => [(1,313),(1,3),(-1,2),(-1,4)]
  | 3 => [(1,61)]
  | 4 => [(1,347)]
  | 5 => [(1,42),(-1,52)]
  | 6 => [(1,328),(-1,338)]
  | 7 => [(1,2),(1,4),(-1,27),(-1,31)]
  | 8 => [(1,2),(1,4),(-1,313),(-1,317)]
  | 9 => [(1,29),(-1,315)]
  | 10 => [(1,52),(-1,338)]
  | 11 => [(1,71),(-1,357)]
  | 12 => [(1,187),(-1,473)]
  | 13 => [(1,199),(-1,485)]
  | 14 => [(1,203),(-1,489)]
  | 15 => [(1,29),(1,315),(-1,52),(-1,338)]
  | 16 => [(1,52),(1,338),(-1,71),(-1,357)]
  | 17 => [(1,71),(1,357),(-1,187),(-1,473)]
  | 18 => [(1,187),(1,473),(-1,199),(-1,485)]
  | 19 => [(1,199),(1,485),(-1,203),(-1,489)]
  | 20 => [(1,203),(1,489)]
  | 21 => [(1,1),(1,1),(-1,29),(-1,315),(-1,52),(-1,338),(-1,71),(-1,357),(-1,187),(-1,473),(-1,199),(-1,485),(-1,203),(-1,489)]
  | _ => []

def bundle (z : ℕ → ℝ) : Cost := fun i => Dual.amount z (terms i.val)

def Matches (C : ℕ → ℕ) (E : ℕ → Edge) (J : ℕ → ℕ) (i : ℕ) : Bool :=
  if h : i < 2621 then
    let j : ArcId := ⟨i,h⟩
    let e := E (J i)
    decide (J i < 93) && decide (C (src j).val = e.u) && decide (C (dst j).val = e.v) &&
      (List.range 22).all fun k => decide (Dual.raw j (terms k) = coord e.w k)
  else false

def covers (C : ℕ → ℕ) (E : ℕ → Edge) (J : ℕ → ℕ) :=
  (List.range 2621).all (Matches C E J)

def admissible (R : ℕ → ℕ) (V : ℕ → List ℕ) (E : ℕ → Edge) (g : ℕ → List Hop) :=
  (List.range 93).all fun i => valid R V (E i) (g i)

theorem aggregate {p : ArcId → ℝ} (h : Flow p)
    {C : ℕ → ℕ} {E : ℕ → Edge} {J : ℕ → ℕ} {R : ℕ → ℕ} {V : ℕ → List ℕ}
    {g : ℕ → List Hop} (a : covers C E J) (b : admissible R V E g)
    {f : LinearCost} (ok : Good (rays R) f) : 0 ≤ f (bundle (col p)) := by
  have step (j : ArcId) :
      J j.val < 93 ∧ C (src j).val = (E (J j.val)).u ∧ C (dst j).val = (E (J j.val)).v ∧
      ∀ k : Fin 22, Dual.raw j (terms k.val) = coord (E (J j.val)).w k.val := by
    have d := List.all_eq_true.mp a j.val (List.mem_range.mpr j.isLt)
    rw [Matches,dite_eq_left j.isLt] at d
    simp only [Bool.and_eq_true,decide_eq_true_eq] at d
    exact ⟨d.1.1.1,d.1.1.2,d.1.2,fun k =>
      of_decide_eq_true (List.all_eq_true.mp d.2 k.val (List.mem_range.mpr k.isLt))⟩
  let W : ArcId → Cost := fun j => read (E (J j.val)).w
  have e : bundle (col p) = ∑ j, p j • W j := by
    ext k
    rw [bundle,Dual.mean,Finset.sum_apply]
    apply sum_congr rfl
    intro j _
    rw [(step j).2.2.2 k]
    rfl
  rw [e]
  apply telescope h W (fun x => V (C x.val)) read
  intro j
  obtain ⟨t,u,v,_⟩ := step j
  dsimp only [W]
  rw [u,v]
  exact passed ok (List.all_eq_true.mp b _ (List.mem_range.mpr t))

end Scan

end
end HP3D.Profile.Compact
