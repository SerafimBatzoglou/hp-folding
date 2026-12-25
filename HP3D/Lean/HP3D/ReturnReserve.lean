module

public import HP3D.ReturnSeparation

/-! From successful finite probes to independent geometric reservations. A source itself must block both participating columns. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


variable {ι β : Type}

namespace Join

def before (j : Join ι β) (a : ι → β) := j.source.back (a j.source.row)
def after (j : Join ι β) (a : ι → β) := j.source.front (a j.source.row)

def left (j : Join ι β) (a : ι → β) := (j.before a).observe 7 a
def right (j : Join ι β) (a : ι → β) := (j.after a).observe 5 a

theorem selected (j : Join ι β) (a : ι → β) : Route.Can j.k j.plus j.hh (j.left a)
    (j.right a) (pay j.k j.plus j.hh (j.left a) (j.right a)) :=
  Route.choose j.k j.plus j.hh (j.left a) (j.right a)

noncomputable def reserve (j : Join ι β) (a : ι → β) (x z : ℤ) : Reservation :=
  ⟨x,z,j.k,j.plus,j.left a,j.right a,(j.selected a).choose,(j.selected a).choose_spec.1⟩

theorem amount (j : Join ι β) (a : ι → β) (x z : ℤ) :
    ((Route.quote j.k j.hh (j.left a) (j.right a) (j.reserve a x z).route):ℝ) =
      j.cash a := congrArg Nat.cast (j.selected a).choose_spec.2

def succeeds (p : Probe ι β) (a : ι → β) (i : ℕ) := p.free i (a (p.row i)) = true

def Accurate (j : Join ι β) (a : ι → β) (x z : ℤ) (free : ℤ → ℤ → Prop) :=
  ∀ u, u = x ∨ u = x+1 → ¬ free u z ∧
    (∀ i : ℕ, i < 8 → succeeds (j.before a) a i → free u (z-(i+1:ℤ))) ∧
    (∀ i : ℕ, i < 6 → succeeds (j.after a) a i → free u (z+(i+1:ℤ)))

theorem guarded {j : Join ι β} {a : ι → β} {x z : ℤ} {free : ℤ → ℤ → Prop}
    (h : j.Accurate a x z free) : (j.reserve a x z).Guarded free := by
  intro u v
  obtain ⟨b,l,r⟩ := h u v
  refine ⟨b,?_⟩
  change ∀ w, z-((j.left a).1:ℤ) ≤ w → w ≤ z+((j.right a).1:ℤ) → w ≠ z → free u w
  intro w i f ne
  rcases ne.lt_or_gt with d|d
  · have s := (j.before a).observe_ok a 7
    unfold left at i
    have e : (z-w-1).toNat < ((j.before a).observe 7 a).1 := by omega
    have y := l _ (by omega : (z-w-1).toNat < 8) (s.2.1 _ e)
    rwa [show z - ((↑(z-w-1).toNat:ℤ)+1) = w by omega] at y
  have s := (j.after a).observe_ok a 5
  unfold right at f
  have e : (w-z-1).toNat < ((j.after a).observe 5 a).1 := by omega
  have y := r _ (by omega : (w-z-1).toNat < 6) (s.2.1 _ e)
  rwa [show z + ((↑(w-z-1).toNat:ℤ)+1) = w by omega] at y

end Join

end HP3D.Profile.Runs.Returns
