module

public import HP3D.DepthSubtotal

/-! Join the two actual halves across the middle gap and charge the backbone including the last outgoing gap. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

variable {t : Sample} {j B M P W w s : ℕ} {χ V δ : ℝ} {p : ℕ → ℝ}
  {a b : Gaps} {f : Bool}
variable {F G : Fin t.n → Row (key j).k}

theorem Input.bridge (d : Input t j χ V p δ B M P W w s)
    (h : Setup (j:=j) t F false χ V p δ B M P W w s b)
    (g : Setup (j:=j) t G true χ V p δ B M P W w s a)
    {k r : ℕ} (e : t.block=a.reverse++[k]++b++[r]) (u : Index t.n → Fin s) :
    volume (both w F G u) + 2*(pay G + pay F) + 2*(positives a + positives b) ≤
      2*HP3D.value t.n t.block + 4*(t.n*B) := by
  have y := d.high
  have m : 2 ≤ t.n := by omega
  have z := d.large
  have a' := make d.depth m d.budget g.ready g.slots (project u true)
  have b' := make d.depth m d.budget h.ready h.slots (project u false)
  obtain ⟨S,X,Y,D,A,C,T⟩ := Pads.meet a' b' k
  have q : runCost G+3+runCost F+1+1 ≤ budget t.n t.block := by
    have := runCost_le h.slots
    have := runCost_le g.slots
    have := Nat.mul_le_mul_right t.len y
    have pos : 0 < B := by have := d.layout; have := d.budget; have := d.room; omega
    have := Nat.le_mul_of_pos_right t.n pos
    rw [budget,t.length,add_mul,one_mul]
    omega
  rw [e] at q
  have l := Sweep.bridge_score A C q
  rw [← e,t.length,z] at l
  have r' : positives a.reverse=positives a := (Parse.oriented true a).2.1
  have p' : positives a+positives b ≤ positives t.block := by
    rw [e,positives_add,positives_add,positives_add,r']
    omega
  unfold both carried
  omega

end

end HP3D.Profile.Runs.Depth
