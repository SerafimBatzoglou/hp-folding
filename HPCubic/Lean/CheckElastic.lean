import CubicHP.Extra.H2

/-! Adversarial checks. Change one legal detour into a locally legal
detour with the same minimum path that hits other strands at height one. -/
open CubicHP.Ratio.Elastic CubicHP.Ratio.Elastic.Extra

def changed : Route :=
  r2_0.map fun s => s.map fun e =>
    if e.kind = .back then {e with kind := .vert} else e

def stamps (n i : ℕ) := [0,2,6,9,13,15,17,22+2*n][i]?.getD 0

def contacts := [(1,3),(1,6),(2,3),(2,5),(2,6)]

example : check r2_0 (slots 2 0) contacts 5 := by decide +kernel
example : changed.map spec = slots 2 0 ∧ changed.flatten.all Arc.check = true := by
  decide +kernel
example : (List.range 23).all (fun i =>
    decide (draw r2_0 (stamps 0) i = draw changed (stamps 0) i)) = true := by
  decide +kernel
example : draw changed (stamps 1) 4 = draw changed (stamps 1) 20 ∧
    draw changed (stamps 1) 17 = draw changed (stamps 1) 19 := by decide +kernel
example : check changed (slots 2 0) contacts 5 = false := by decide +kernel
example : check r2_0 (slots 2 1) contacts 5 = false := by decide +kernel
example : check r2_0 (slots 2 0) [(1,3),(1,3),(2,3),(2,5),(2,6)] 5 = false := by
  decide +kernel
example : check r2_0 (slots 2 0) [(1,2),(1,6),(2,3),(2,5),(2,6)] 5 = false := by
  decide +kernel
example : check r2_0 (slots 2 0) contacts 6 = false := by decide +kernel
