module

public import SquareFold.DirectedShort

/-! The directed move table in half contacts. A move with
only the second arm advancing one and no tail is encoded with
the opposite arm first. Both orders of the arms are available. -/
@[expose] public section
namespace SquareFold.Directed
open Drawing

def small (f E U : ℕ) : Replay.Options :=
  if E = 1 then (if f < 4 ∧ U = 0 then [(3,2)] else [])
  else if f = 7 then (if U = 0 then [(3,2)] else [(6,4)])
  else if f = 2 ∨ f = 3 then
    if U = 0 then [(1,4)] else if U = 2 then [(6,6)] else []
  else []

def routes (f D E U : ℕ) : Replay.Options :=
  if D%2 ≠ E%2 ∨ U%2 ≠ 0 then []
  else if D = 1 then small f E U
  else if E = 1 then []
  else if D%2 = 0 then Replay.even f D E U else Replay.odd f D E U

variable {D E U f g : ℕ} {d e r R v : ℤ} {M : ℤ → Prop}

theorem small_ok (a : Size E e) (b : Size U r) (l : 1 ≤ E) (p : E%2 = 1)
    (q : U%2 = 0) (room : 1+(e+r) < R)
    (o : M 0) (t : M R) (x : M 1) (y : M (R-e)) (z : M (R-(e+r)))
    (h : (g,v) ∈ small f E U) : Produces f g 1 (e+r) R M v := by
  obtain ⟨a1,a2,a3⟩ := a
  obtain ⟨b1,b2,b3⟩ := b
  rw [small] at h
  split at h
  · split at h
    · rename_i w
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      rw [show e+r=1 by omega] at z ⊢
      exact both_short w.1 (by omega) x z
    contradiction
  have le : 3 ≤ e := by omega
  have pe : e%2=1 := by omega
  split at h
  · subst f
    have m := short_pivot le pe (by omega : 1+e < R) x y
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      rw [show e+r=e by omega]
      exact single_route m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact pair_route (m.extend (by unfold flat; decide) (by decide) (by intro; decide)
      (by omega) (by omega) room x z)
  split at h
  · have sf : flat f := by unfold flat; omega
    have ef : east f := by unfold east; omega
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      rw [show e+r=e by omega]
      exact pair_route (short_long sf ef le pe (by omega) o t x y)
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      have er : r=2 := by omega
      subst r
      exact side_double sf ef le pe room o t x y z
    contradiction
  contradiction

theorem routes_ok (a : Size D d) (b : Size E e) (c : Size U r)
    (dl : 1 ≤ D) (el : 1 ≤ E) (room : d+(e+r) < R)
    (o : M 0) (t : M R) (x : M d) (y : M (R-e)) (z : M (R-(e+r)))
    (vf : valid f) (h : (g,v) ∈ routes f D E U) : Produces f g d (e+r) R M v := by
  rw [routes] at h
  split at h
  · contradiction
  split at h
  · subst D
    have eq : d=1 := a.exactSmall (by decide)
    subst d
    exact small_ok b c el (by omega) (by omega) room o t x y z h
  split at h
  · contradiction
  have req : Request D E U d e r R M :=
    ⟨a,b,c,by omega,by omega,by omega,by omega,room,o,t,x,y,z⟩
  exact req.unsigned vf h

end SquareFold.Directed
