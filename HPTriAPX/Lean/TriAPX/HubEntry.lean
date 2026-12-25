module
public import TriAPX.HubPrefix

/-! Clearance at the third sector. The initial horizontal ray and the
final downward ray avoid every site of the two turned units. -/
@[expose] public section
namespace TriAPX.Hub

structure Crown (H : Hub) where
  path : Route
  start : path.start = (-H.e,-H.K)
  exit : path.finish.1 = H.e
  sites : ∀ z, path.visits z → z.2 ≤ -H.K ∧ H.K-H.e ≤ z.1-z.2 ∧
    (z.2 = -H.K → z.1 = -H.e)
  low : ∀ z, path.visits z → z.1 = H.e → path.finish.2 ≤ z.2

structure Open (H : Hub) (P : Route) : Prop where
  start : P.start = (H.K,1)
  exit : P.finish.1 = H.e
  high : ∀ z, P.visits z → z.2 = 1 → z.1 ≤ H.K
  low : ∀ z, P.visits z → z.1 = H.e → P.finish.2 ≤ z.2

namespace Wing
variable {H : Hub} (A B : Wing H) (C : Crown H)

theorem exterior {z : Site} (m : (A.approach B).visits z) :
    (z.2 = 1 → z.1 ≤ H.K) ∧
    (z.2 ≤ -H.K → z.1 < 0) ∧
    (z.2 ≤ -H.K → H.K-H.e ≤ z.1-z.2 → z.2 = -H.K) := by
  have := H.gap
  have := H.pos
  rcases (A.pieces B z).mp m with ((l|f)|n)|b|s
  · have := H.lead_sites l; omega
  · have := A.first_sites f; omega
  · have := H.north_sites n; omega
  · have := B.second_sites b; omega
  obtain ⟨x,_,y⟩ := H.south_sites s
  have := gauge_le.mp y.le
  omega

theorem join_crown : (A.approach B).Meets C.path := by
  refine ⟨(A.endpoints B).2.trans C.start.symm,?_⟩
  intro z p q
  obtain ⟨y,d,g⟩ := C.sites z q
  have e := (A.exterior B p).2.2 y d
  rw [(A.endpoints B).2]
  exact Prod.ext (g e) e

def complete := (A.approach B).append C.path (A.join_crown B C)

theorem open_ends : H.Open (A.complete B C) := by
  unfold complete
  have := H.pos
  have := H.gap
  have u := (C.sites C.path.finish ⟨_,C.path.nonneg,le_rfl,rfl⟩).1
  constructor
  · rw [Route.append_start,(A.endpoints B).1]
  · rw [Route.append_finish,C.exit]
  · intro z m y
    rw [Route.append_visits] at m
    rcases m with m|m
    · exact (A.exterior B m).1 y
    have := (C.sites z m).1
    omega
  intro z m x
  rw [Route.append_finish]
  rw [Route.append_visits] at m
  rcases m with m|m
  · have := (A.exterior B m).2.1
    omega
  exact C.low z m x

end Wing
end TriAPX.Hub
