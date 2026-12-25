module

public import FccHP.RouteSeparate

/-! Join the two opposite approaches to the chosen path in the
private Z plane. All endpoints are included. -/
@[expose] public section
namespace FccHP.Route
variable {v u H z d l : ℤ}
open Connect
variable {h r r' z' : ℤ} {p q : Tip} {s : Bool} {x : Site}

def Zone (h H r r' z : ℤ) (p q : Tip) (x : Site) :=
  (Approach true h H r z p x ∨ Roof (h+r) (-(h+r')) H z x) ∨
    Approach false h H r' z q x

theorem span (large : 0 < h) (rp : 0 < r) (rq : 0 < r')
    (py : p.y < H) (qy : q.y < H) (pz : p.z < z) (qz : q.z < z)
    (length : cost H r z p + cost H r' z q + (h+r) - (-(h+r')) + 1 ≤ l) :
    Connect (p.atPlane true h) (q.atPlane false h) l (Zone h H r r' z p q) := by
  let t := l - cost H r z p - cost H r' z q
  have a := approach true h rp py pz
  have c := (approach false h rq qy qz).flip
  have b := roof (u := h+r) (v := -(h+r')) (H := H) (z := z) (l := t)
    (by omega) (by unfold t; omega)
  have ab := a.join b (fun _ ap bp => ap.meet_roof bp py)
  have abc := ab.join c (by
    rintro x (ap|bp) cp
    · exact (opposite ap cp large rp rq).elim
    exact cp.meet_roof bp qy)
  rw [show l = cost H r z p + t + cost H r' z q by unfold t; omega]
  exact abc

theorem Zone.exterior (a : Zone h H r r' z p q x) (rp : 0 < r) (rq : 0 < r') :
    x.1 > h ∨ x.1 < -h ∨ H < x.2.1 ∨ x = p.atPlane true h ∨ x = q.atPlane false h := by
  rcases a with (ap|b)|cp
  · have aa := ap.beyond rp
    by_cases e : x.1 = h
    · exact .inr (.inr (.inr (.inl (aa.2 e))))
    left; exact lt_of_le_of_ne aa.1 (Ne.symm e)
  · rcases b.2 with e|e|e
    · exact .inr (.inr (.inl e))
    · left; rw [e]; dsimp; omega
    · right; left; rw [e]; dsimp; omega
  · have cc := cp.beyond rq
    by_cases e : -x.1 = h
    · exact .inr (.inr (.inr (.inr (cc.2 e))))
    right; left; have lo : h ≤ -x.1 := cc.1; omega

end FccHP.Route
