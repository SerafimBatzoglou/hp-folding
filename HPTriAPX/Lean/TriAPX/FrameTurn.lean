module
public import TriAPX.ReleasePlug

/-! Rotations and placements of the first two units. In the global
chart the initial ray has height positive one. -/
@[expose] public section
namespace TriAPX

theorem Route.at_image {P : Route} {f : Site → Site} {one : Function.Injective f}
    {step : ∀ x y, Adj x y → Adj (f x) (f y)} {z : Site} :
    (P.placed f one step).visits z ↔ ∃ u, P.visits u ∧ f u = z := by
  constructor
  · rintro ⟨i,l,r,e⟩
    exact ⟨_,⟨i,l,r,rfl⟩,e⟩
  rintro ⟨u,⟨i,l,r,rfl⟩,e⟩
  exact ⟨i,l,r,e⟩

namespace Turn

def rot (z : Site) : Site := (-z.2,z.1-z.2)
def twice (z : Site) : Site := (z.2-z.1,-z.1)

theorem two (z : Site) : rot (rot z) = twice z := by
  simp [rot,twice]
  omega

theorem three (z : Site) : rot (twice z) = z := by
  simp [rot,twice]

theorem unique : Function.Injective rot := by
  intro z u e
  simp only [rot,Prod.mk.injEq] at e
  exact Prod.ext (by omega) (by omega)

theorem unique₂ : Function.Injective twice :=
  Function.LeftInverse.injective three

theorem unit (z u : Site) (h : Adj z u) : Adj (rot z) (rot u) := by
  obtain ⟨x,y⟩ := z
  obtain ⟨v,w⟩ := u
  simp [Adj,dirs,rot] at h ⊢
  omega

theorem unit₂ (z u : Site) (h : Adj z u) : Adj (twice z) (twice u) := by
  rw [← two,← two]
  exact unit _ _ (unit z u h)

theorem norm (z : Site) : gauge (rot z) = gauge z := by
  simp only [rot,gauge,abs_eq_max_neg]
  omega

theorem norm₂ (z : Site) : gauge (twice z) = gauge z := by
  rw [← two,norm,norm]

theorem ray (K t : ℤ) : rot (-K+1-t,-K-t) = (K+t,1) := by
  simp only [rot,Prod.mk.injEq]
  omega

end Turn

structure Hub where
  K : ℤ
  e : ℤ
  pos : 0 < e
  gap : 1 < K-e

namespace Hub

structure Wing (H : Hub) where
  path : Route
  left : path.start = (-H.e,-H.K)
  right : path.finish = (H.e,H.e-H.K)
  sites : ∀ z, path.visits z → H.K-H.e ≤ -z.2 ∧ H.K-H.e ≤ z.1-z.2 ∧
    (gauge z ≤ H.K → z = path.start ∨ z = path.finish)

namespace Wing
variable {H : Hub} (W : Wing H) {z : Site}

def first := W.path.placed Turn.rot Turn.unique Turn.unit
def second := W.path.placed Turn.twice Turn.unique₂ Turn.unit₂

theorem first_ends : W.first.start = (H.K,H.K-H.e) ∧ W.first.finish = (H.K-H.e,H.K) := by
  change Turn.rot W.path.start = _ ∧ Turn.rot W.path.finish = _
  rw [W.left,W.right]
  simp only [Turn.rot,Prod.mk.injEq]
  omega

theorem second_ends : W.second.start = (H.e-H.K,H.e) ∧ W.second.finish = (-H.K,-H.e) := by
  change Turn.twice W.path.start = _ ∧ Turn.twice W.path.finish = _
  rw [W.left,W.right]
  simp only [Turn.twice,Prod.mk.injEq,and_true]
  omega

theorem first_sites (m : W.first.visits z) :
    H.K-H.e ≤ z.1 ∧ H.K-H.e ≤ z.2 ∧
    (gauge z ≤ H.K → z = W.first.start ∨ z = W.first.finish) := by
  obtain ⟨u,p,rfl⟩ := Route.at_image.mp m
  obtain ⟨a,b,t⟩ := W.sites u p
  rw [Turn.norm]
  exact ⟨a,b,fun h => (t h).imp (congrArg Turn.rot) (congrArg Turn.rot)⟩

theorem second_sites (m : W.second.visits z) :
    z.1 ≤ H.e-H.K ∧ H.K-H.e ≤ z.2-z.1 ∧
    (gauge z ≤ H.K → z = W.second.start ∨ z = W.second.finish) := by
  obtain ⟨u,p,rfl⟩ := Route.at_image.mp m
  obtain ⟨a,b,t⟩ := W.sites u p
  rw [Turn.norm₂]
  refine ⟨?_,?_,fun h => (t h).imp (congrArg Turn.twice) (congrArg Turn.twice)⟩ <;>
    simp only [Turn.twice] <;> omega

end Wing
end Hub
end TriAPX
