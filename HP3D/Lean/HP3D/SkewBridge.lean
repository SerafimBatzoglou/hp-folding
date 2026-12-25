module

public import HP3D.SkewSetup

/-! Pass the two complete faces to the same bounded-turn optimizer used in the target reduction, including the true middle and terminal gaps. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
variable {t : Sample} {n B M P W w s : ℕ} {p V δ : ℝ} {x y b : Gaps} {f : Bool}
  {F : Fin n → List Bool}

variable {G : Fin n → List Bool}

theorem Scale.bridge (g : Scale t n B M P W w s V p δ)
    (h : Setup F false B M W w s V p δ y) (e : Setup G true B M W w s V p δ x)
    {k r : ℕ} (l : t.block=x.reverse++[k]++y++[r]) (a b : Fin n → Fin s) :
    volume (both w F G a b) + 2*(positives x+positives y) ≤
      2*HP3D.value t.n t.block+4*(t.n*B) := by
  obtain ⟨i,ci,q⟩ := h.close a
  obtain ⟨j,cj,u⟩ := e.close b
  obtain ⟨S,X,Y,p,z⟩ := meet u q k
  have d := g.high
  have v := g.spare
  have o := g.long
  have c : j+3+i+1+1 ≤ budget t.n t.block := by
    have := g.room.count
    have m := Nat.mul_le_mul_right t.len (show 100 ≤ t.n by omega)
    have := Nat.mul_le_mul_right B (show n ≤ t.n by omega)
    have := Nat.le_mul_of_pos_right t.n (show 0<B by omega)
    rw [budget,t.length,add_mul,one_mul]
    omega
  rw [l] at c
  have t' := Sweep.bridge_score p z c
  rw [← l,t.length,o] at t'
  have r' : positives x.reverse=positives x := (Parse.oriented true x).2.1
  have p' : positives x+positives y ≤ positives t.block := by
    rw [l,positives_add,positives_add,positives_add,r']
    omega
  unfold both
  omega

end

end HP3D.Profile.Runs.Skew
