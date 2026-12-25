module

public import SquareHP.AxisMeet
import Mathlib.Tactic.Ring

/-! A path that loses little distance in its main direction can meet
    the perimeter of a reading square only on its forward open side. -/
@[expose] public section
namespace SquareHP

def advance (v p q : Site) := v.1*(q.1-p.1) + v.2*(q.2-p.2)

theorem advance_add (v p x q : Site) :
    advance v p x + advance v x q = advance v p q := by unfold advance; ring

theorem advance_reverse (v p q : Site) : advance (-v) q p = advance v p q := by
  simp only [advance,Prod.fst_neg,Prod.snd_neg]
  ring

theorem advance_max (p q : Site) : ∃ v ∈ dirs, advance v p q = supDist p q := by
  have h : q.1-p.1 = supDist p q ∨ p.1-q.1 = supDist p q ∨
      q.2-p.2 = supDist p q ∨ p.2-q.2 = supDist p q := by unfold supDist; omega
  rcases h with h|h|h|h
  · exact ⟨(1,0),by decide,by simpa [advance]⟩
  · exact ⟨(-1,0),by decide,by simp [advance,h]⟩
  · exact ⟨(0,1),by decide,by simpa [advance]⟩
  · exact ⟨(0,-1),by decide,by simp [advance,h]⟩

theorem advance_bound {v : Site} (u : v ∈ dirs) (p q : Site) :
    advance v p q ≤ Box.dist p q := by
  simp only [dirs,Finset.mem_insert,Finset.mem_singleton] at u
  rcases u with rfl|rfl|rfl|rfl <;> simp [advance,Box.dist] <;> omega

theorem Box.dist_comm (p q : Site) : Box.dist p q = Box.dist q p := by
  unfold Box.dist
  omega

def OpenSide (v p x : Site) (r : ℤ) :=
  advance v p x = r ∧ -r < advance (Flux.ccw v) p x ∧ advance (Flux.ccw v) p x < r

theorem open_side {p x v : Site} {r : ℤ} (u : v ∈ dirs) (eq : supDist p x = r)
    (close : Box.dist p x - advance v p x < r) : OpenSide v p x r := by
  simp only [dirs,Finset.mem_insert,Finset.mem_singleton] at u
  unfold supDist at eq
  unfold Box.dist at close
  rcases u with rfl|rfl|rfl|rfl <;> simp [OpenSide,advance,Flux.ccw] at close ⊢ <;> omega

structure Bearing (p q v : Site) (t δ : ℤ) : Prop where
  unit : v ∈ dirs
  main : advance v p q = supDist p q
  time : Box.dist p q ≤ t
  close : t - advance v p q ≤ δ

namespace Bearing
variable {p q v : Site} {t δ : ℤ} (B : Bearing p q v t δ)
include B

theorem reverse : Bearing q p (-v) t δ :=
  ⟨dir_neg B.unit,by rw [advance_reverse,B.main,supDist_comm],by rw [Box.dist_comm]; exact B.time,
    by rw [advance_reverse]; exact B.close⟩

theorem deviation {x : Site} (travel : Box.dist p x + Box.dist x q ≤ t) :
    Box.dist p x - advance v p x ≤ δ := by
  have := advance_bound B.unit x q
  have := advance_add v p x q
  have := B.close
  omega

theorem side {x : Site} {r : ℤ} (small : δ < r)
    (travel : Box.dist p x + Box.dist x q ≤ t) (eq : supDist p x = r) : OpenSide v p x r :=
  open_side B.unit eq ((B.deviation travel).trans_lt small)

end Bearing
end SquareHP
