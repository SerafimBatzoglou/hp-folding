module

public import FccHP.GroupDistance
public import Mathlib.Data.Fintype.Sum

/-! Local-code geometry. The two endpoints of an edge share a site.
No two edge occurrences do, even on different kinds of edge. -/
@[expose] public section
namespace FccHP
open Seven
variable {g p bits : ℕ} {V : Type}
namespace Tripartite
variable {G : Tripartite V g} {i j l r u v : Inner g p}
  {x y a b e : Fin g} {t : Fin p}
  {c : Inner g p → Option (Side g p × Side g p)}
variable {B : Finset (Inner g p)} {W : Finset (Endpoint g p)}
  {D : Family bits p g} {pos : 0 < bits} {w : Word} {f : Fold w} {h : D.Layout pos w}
  {code : V → Fin p → Bits bits}

abbrev Stream (g : ℕ) := (Fin g ⊕ Fin (2*g)) × Bool

def endpoint (u : Stream g) (z : Fin p) : Endpoint g p :=
  (Sum.elim (fun i => .inl (i,z)) (fun i => .inr (i,z)) u.1,u.2)

def streamOf (k : Endpoint g p) : Stream g :=
  (Sum.elim (fun i => .inl i.1) (fun i => .inr i.1) k.1,k.2)

theorem stream_time (u : Stream g) (z : Fin p) :
    (streamOf (endpoint u z),time (endpoint u z)) = (u,z) := by
  rcases u with ⟨i|i,b⟩ <;> rfl

theorem endpoint_eta (k : Endpoint g p) : endpoint (streamOf k) (time k) = k := by
  rcases k with ⟨i|i,b⟩ <;> rfl

theorem endpoint_name (G : Tripartite V g) (u : Stream g) (z t : Fin p) :
    G.name (endpoint u z) = G.name (endpoint u t) := by
  rcases u with ⟨i|i,b⟩ <;> rfl

theorem stream_count (g : ℕ) : Fintype.card (Stream g) = 6*g := by
  simp [Stream]
  omega

theorem references_injective (h : D.Layout pos w) :
    Function.Injective (Sum.elim h.middle.ref h.sides.ref) := by
  have ne (i l) : h.middle.ref i ≠ h.sides.ref l := by
    intro eq
    have m := (h.middle.interval (h.middle.at_ref i)).1
    rw [eq] at m
    exact (Nat.not_lt_of_le m) (h.sides.interval (h.sides.at_ref l)).2
  rintro (i|l) (j|r) eq
  · exact congrArg Sum.inl (h.middle.injective eq)
  · exact (ne _ _ eq).elim
  · exact (ne _ _ eq.symm).elim
  · exact congrArg Sum.inr (h.sides.injective eq)

theorem two_endpoints (h : D.Layout pos w) (f : Fold w) :
    Function.Injective (fun x : Endpoint g p => (atSite h f x,x.2)) := by
  intro x y eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  exact Prod.ext (references_injective h (f.unique a)) b

theorem site_bound (h : D.Layout pos w) (f : Fold w)
    (K : Finset (Endpoint g p)) (U : Finset Site)
    (inside : ∀ x ∈ K, atSite h f x ∈ U) : K.card ≤ 2*U.card := by
  have sub : Set.MapsTo (fun x : Endpoint g p => (atSite h f x,x.2))
      (↑K) (↑(U ×ˢ (Finset.univ : Finset Bool))) :=
    fun x m => Finset.mem_product.mpr ⟨inside x m,Finset.mem_univ _⟩
  simpa [Nat.mul_comm] using Finset.card_le_card_of_injOn _ sub (two_endpoints h f).injOn

end Tripartite
end FccHP
