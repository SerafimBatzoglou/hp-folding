module
public import TriAPX.SupplyArch

/-! The upper connectors between gate disks, with the first and last
also defined for a list of zero gates. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions)

def dock : ℕ → ℤ
  | 0 => c 0 P.k
  | i+1 => P.gate i+P.port

theorem slitPos : 0 < c 0 P.k ∧ c 0 P.k ≤ P.M := by
  have g : 0 < c 0 P.k ∧ c 0 P.k ≤ P.K := socket 0 P.frameScale
  exact ⟨g.1,g.2.trans (P.buffer.2.1.trans (P.buffer.2.2.1.trans P.threshold.2))⟩

theorem dockBounds {i : ℕ} (h : i ≤ P.N) : 0 < P.dock i ∧ P.dock i ≤ P.Z := by
  have := P.threshold
  cases i with
  | zero =>
    rw [dock]
    have := P.slitPos
    have := P.distances.2.1
    omega
  | succ i =>
    rw [dock]
    have := P.gateBounds (show i < P.N from h)
    have := P.room
    have := P.terminal
    omega

theorem firstRise {i : ℕ} (h : i < P.N) : P.dock i < P.supply i-10 := by
  have := P.threshold
  cases i with
  | zero =>
    rw [dock]
    have := P.slitPos
    have := P.supplyBounds h
    omega
  | succ i =>
    rw [dock]
    have := (P.supplyGap (j := i+1) (Nat.lt_succ_self i)).1
    omega

theorem gateOrder {i : ℕ} (h : i < P.N) :
    P.dock i < P.gate i-P.port ∧ P.gate i-P.port < P.dock (i+1) := by
  have g := P.firstRise h
  have := P.widthBound true i
  have := P.terminal
  rw [supply] at g
  rw [dock]
  omega

variable (i : Fin P.N)

def markerAscent : P.Ascent (P.dock i) (P.gate i-P.port-10) where
  y := P.supply i-10
  left := P.firstRise i.isLt
  right := by
    have := P.widthBound true i
    rw [supply]
    omega
  upper := {
    path := P.supplyMark i
    start := (P.supplyEnds i).1
    finish := (P.supplyEnds i).2
    sites m := by
      have g := P.supplySites i m
      exact ⟨g.1,g.2.1,by omega⟩ }
  high m := (P.supplySites i m).2.2.1

def toGate := (P.markerAscent i).arch (show P.gate i-P.port-10 < P.gate i-P.port by omega)

theorem toGateSites {z : Site} (m : (P.toGate i).path.visits z) : -P.T ≤ z.2 ∧ z.2 ≤ -1 :=
  (P.markerAscent i).archSites _ m

def finalRise : P.Ascent (P.dock P.N) (P.innerFoot 0) where
  y := P.Z+28*P.M
  left := by have := P.dockBounds le_rfl; have := P.threshold; omega
  right := P.eastBound.1
  upper := Across.flat _ P.eastBound.1.le
  high m := by
    have := (Across.flatSites P.eastBound.1.le m).2.2
    omega

theorem finalSites {z : Site} (m : P.finalRise.path.visits z) :
    z.1 ≤ P.Z+28*P.M ∨ z.2 = -1 := by
  rw [Ascent.path,Route.append_visits] at m
  rcases m with h|h
  · exact Or.inl (P.finalRise.approachSites h).2.1
  exact Or.inr (Across.flatSites P.eastBound.1.le h).2.2

end TriAPX.Patch.Dimensions
