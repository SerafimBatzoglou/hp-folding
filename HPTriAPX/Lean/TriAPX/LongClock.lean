module
public import TriAPX.RackBoundary

/-! Assemble the L join with its adjacent visits. The clock between
hydrophobic endpoints is independent of the shift of the large disk. -/
@[expose] public section
namespace TriAPX.Slots.Outer
variable {k : ℕ} {T : ℤ} (A : Outer k T)

theorem enter : (A.rack.visit (7*k-1) A.earlier).Meets A.S.boundary := by
  have t := A.live
  have a := (A.rack.ends A.earlier).2.trans A.endpoints.1.symm
  refine ⟨a,?_⟩
  intro z x y
  rcases A.touch _ y x with ⟨_,e⟩|⟨e,_⟩
  · exact e.trans a.symm
  omega

def initial := (A.rack.visit _ A.earlier).append A.S.boundary A.enter

theorem leave : A.initial.Meets (A.rack.visit (7*k) A.later) := by
  have t := A.live
  unfold initial
  constructor
  · rw [Route.append_finish]
    exact A.endpoints.2.trans (A.rack.ends A.later).1.symm
  intro z x y
  rw [Route.append_visits] at x
  rw [Route.append_finish]
  rcases x with u|u
  · have := A.rack.different_visits _ _ u y
    omega
  rcases A.touch _ u y with ⟨e,_⟩|⟨_,e⟩
  · omega
  exact e

def joined := A.initial.append (A.rack.visit _ A.later) A.leave

def distance := A.initial.len + A.rack.firstH _ A.later - A.rack.lastH _ A.earlier

theorem time :
    A.distance = (A.rack.unit _ A.earlier).margin (rear k (7*k-1)) true+1+
      (6*A.S.R-A.S.w+2*A.S.K)+(A.rack.unit _ A.later).margin (rear k (7*k)) false+1 := by
  change ((A.rack.unit _ A.earlier).draw (rear k (7*k-1))).len+A.S.boundary.len+
    A.rack.firstH _ A.later-A.rack.lastH _ A.earlier = _
  rw [Mount.length,A.S.length,Rack.firstH,Rack.lastH]
  ring

theorem invariant (B : Outer k T) (same : A.rack = B.rack) (radius : A.S.R = B.S.R) :
    A.distance = B.distance := by
  rw [A.time,B.time,A.scale,B.scale,A.width,B.width,radius,same]

theorem bounds : 6*A.S.R ≤ A.distance ∧ A.distance ≤ 6*A.S.R+4*A.S.K := by
  let M := A.rack.unit _ A.earlier
  let N := A.rack.unit _ A.later
  let x := rear k (7*k-1)
  let y := rear k (7*k)
  have u := M.budget x
  have v := N.budget y
  rw [M.length,Strip.steps] at u
  rw [N.length,Strip.steps] at v
  have := M.label
  have := N.label
  have := M.margin_pos x true
  have := M.margin_pos x false
  have := N.margin_pos y true
  have := N.margin_pos y false
  have := A.S.gap
  have := A.scale
  have := A.thin
  have e := A.time
  change A.distance = M.margin x true+1+(6*A.S.R-A.S.w+2*A.S.K)+N.margin y false+1 at e
  omega

end TriAPX.Slots.Outer
