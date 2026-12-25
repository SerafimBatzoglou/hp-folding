module

public import HP3D.NoVisitors

/-! At a lift, reclaim the home column. At the last pass, obtain the unused upper column beyond the run. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Assembly
open Relay Trade Run EvenRun Transfer Extension

open Tier

def space (q : Event) (z : Scene) (w : Pos) (t : Tier) :=
  Available z.s (jobs q z) z.i.1 (addr z + w,t)

theorem free_at : ∀ᶠ z in bulk, liftable z ∨ ¬M z →
    ∀ j, At z j → ∀ t, (lineAt z).free j t := by
  filter_upwards [interior,lift_order] with z g d a j h t
  apply (Release.changeAt z.fits (Endcap.policy z.fits) z.i.1).free_remains
  apply is_free z.fits (index_ok g).1 (inner_ok g).1 h.1 h.2
  exact a.elim (fun b => .inr (.inr ⟨inner_ok g,b.1,d b⟩)) fun b => .inl (Bool.not_eq_true .. |>.mp b)

theorem at_low : ∀ᶠ z in bulk, ∀ i, At z i → ∀ j, At (low z) j →
    Swap.links z.s z.i.1 i (low z).i.1 j := by
  filter_upwards [low_addr] with z h i u j v
  exact ⟨h.1.symm,by rw [u.place,h.2.symm]; exact v.place.symm⟩

variable {q : Event} (v : Suitable q)
include v

theorem no_send : ∀ᶠ z in bulk, ¬D z → ∀ i, At z i → ¬swaps q z.fits z.i.1 i := by
  filter_upwards [erased_miss] with z e a i g t
  exact a (e (v z (sends g t)).2.1)

theorem unoccupied : ∀ᶠ z in bulk, quiet z → liftable (low z) ∨ ¬M (low z) →
    ∀ t, t ≠ center → space q z (0,1) t := by
  filter_upwards [both,no_send v,here,below.via here,below.via interior,below.via free_at,at_low]
    with z b d a e g y u h p t n
  obtain ⟨i,r⟩ := a
  obtain ⟨j,s⟩ := e
  have l := u i r j s
  have x := b h i r t
  have w := free_exterior (permits v.feasible z.fits) l (index_ok g).1 n (d h.1.1 i r)
    (fun _ _ c => unclaimed l n (y p j s t) x.1 x.2 c)
  rw [← l.2,r.place] at w
  exact w

theorem start_space : ∀ᶠ z in bulk, launch z → ∀ t, t ≠ center → space q z 0 t := by
  filter_upwards [below.inverse.via (unoccupied v),below.inverse.via low_addr,
    below.inverse.undo] with z a b d h t n
  have e : below.go (above z) = z := by rw [Move.inv_inv] at d; exact d
  have m : M (low (above z)) := by rw [show low (above z) = z from e]; exact Run.reserve (F_info h.1.1).1
  have u := a ⟨⟨h.2,.inl m⟩,.inl m⟩ (.inl (by rw [show low (below.inverse.go z) = z from e]; exact h.1)) t n
  have r := rebase (q := (addr (above z)+(0,1),t)) n b.1.symm u
  change color (below.go (above z)).i.1 = _ ∧ addr (below.go (above z)) = addr (above z)+(0,1) at b
  unfold space
  rw [add_zero]
  change Available z.s (jobs q z) (below.go (above z)).i.1 (addr (above z)+(0,1),t) at r
  rwa [← b.2,e] at r

def ending (z : Scene) := S z ∧ ¬D (next (next z)) ∧ ¬M (next (low z))

omit v in
theorem single_after : ∀ᶠ z in bulk, S z ↔ Exchange.Single (next z) := by
  filter_upwards [next_test] with z n
  rw [Exchange.Single,next,n]; rfl

theorem finish_space : ∀ᶠ z in bulk, ending z → space q z (1,1) top := by
  filter_upwards [ahead.via (unoccupied v),single_after,forward,right_addr] with z a e b d h
  have s := e.mp h.1
  have t : ¬M (below.go (next z)) := by rw [show below.go (next z) = next (low z) from b]; exact h.2.2
  have g := a ⟨⟨(Exchange.single_info s).2.1,.inr s⟩,.inr h.2.1⟩ (.inr t) top (by decide)
  change Available z.s (jobs q z) (next z).i.1 (addr (next z)+(0,1),top) at g
  rw [d.1,d.2,add_assoc] at g
  exact g

end Assembly
end Scene
end
end HP3D.Profile
