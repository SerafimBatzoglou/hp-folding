module
public import TriAPX.CellArms

/-! Both approaches have the same length formula. A central route
may bulge past the ports only strictly above its baseline. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Cell
variable {P : Dimensions} (W : Cell P)

def arm (t : Bool) := if W.high then W.ramp t else W.low t

theorem armEnds (t : Bool) :
    (W.arm t).start = W.outer t ∧ (W.arm t).finish = W.portAt t := by
  unfold arm
  split
  · exact W.rampEnds t (by assumption)
  exact W.lowEnds t (by simp_all)

theorem armLen (t : Bool) : (W.arm t).len = half P-P.port+W.b := by
  unfold arm
  split
  · rfl
  cases t
  · change W.c-P.port-(W.c-half P)+W.b = _
    ring
  change W.c+half P-(W.c+P.port)+W.b = _
  ring

theorem armSites (t : Bool) {z : Site} (m : (W.arm t).visits z) :
    W.Side (distX W.c t z.1) z.2 := by
  unfold arm at m
  split at m
  · exact W.rampSites t (by assumption) m
  exact W.lowSites t (by simp_all) m

theorem opposite {z : Site} (l : (W.arm false).visits z) (r : (W.arm true).visits z) : False := by
  have a : P.port ≤ W.c-z.1 := (W.armSites false l).1
  have b : P.port ≤ z.1-W.c := (W.armSites true r).1
  have := P.terminal
  omega

structure Plug (W : Cell P) where
  path : Route
  start : path.start = W.portAt false
  finish : path.finish = W.portAt true
  sites : ∀ {z}, path.visits z →
    20*|z.1-W.c| < P.step ∧ W.mid ≤ z.2 ∧ z.2 ≤ W.mid+W.height ∧
    (z.2 = W.mid → |z.1-W.c| ≤ P.port)

namespace Plug
variable {W} (B : W.Plug)

theorem joint (t : Bool) {z : Site} (v : (W.arm t).visits z) (g : B.path.visits z) :
    z = W.portAt t := by
  have x := W.armSites t v
  have p := B.sites g
  have s : distX W.c t z.1 ≤ |z.1-W.c| := by
    unfold distX; rw [abs_eq_max_neg]; split <;> omega
  have y := (W.ends x).1 (by omega)
  have z₀ : distX W.c t z.1 = P.port := le_antisymm (s.trans (p.2.2.2 y)) x.1
  exact Prod.ext (show z.1 = sx W.c t P.port by rw [←z₀,sx_dist]) y

theorem enter : (W.arm false).Meets B.path where
  edge := (W.armEnds false).2.trans B.start.symm
  overlap _ h k := (B.joint false h k).trans (W.armEnds false).2.symm

def entered := (W.arm false).append B.path B.enter

theorem exit : B.entered.Meets (W.arm true).reverse where
  edge := by rw [entered,Route.append_finish,B.finish,Route.reverse_start,(W.armEnds true).2]
  overlap z h k := by
    rw [entered,Route.append_visits] at h
    rw [Route.reverse_visits] at k
    rw [entered,Route.append_finish,B.finish]
    exact h.elim (fun l => (W.opposite l k).elim) (B.joint true k)

def run := B.entered.append (W.arm true).reverse B.exit

theorem ends : B.run.start = W.outer false ∧ B.run.finish = W.outer true := by
  rw [run,Route.append_start,Route.append_finish,entered,Route.append_start,
    Route.reverse_finish,(W.armEnds true).1,(W.armEnds false).1]
  trivial

theorem length : B.run.len = 2*half P+2*W.b+(B.path.len-2*P.port) := by
  change (W.arm false).len+B.path.len+(W.arm true).len = _
  rw [W.armLen,W.armLen]
  ring

theorem middle {i : ℤ} (l : 0 ≤ i) (h : i ≤ B.path.len) :
    B.run.atTime (half P-P.port+W.b+i) = B.path.atTime i := by
  rw [←W.armLen false,run,Route.earlier _ _ _ (show _ ≤ (W.arm false).len+B.path.len from
    add_le_add_right h _),entered,Route.later _ _ _ l]

theorem pieces {z : Site} (m : B.run.visits z) :
    ((W.arm false).visits z ∨ B.path.visits z) ∨ (W.arm true).visits z := by
  rwa [run,Route.append_visits,entered,Route.append_visits,Route.reverse_visits] at m

end Plug
end TriAPX.Patch.Dimensions.Cell
