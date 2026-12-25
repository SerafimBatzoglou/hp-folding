module

public import HP3D.RelayUnion

/-! One chart and one address marking for the whole sheet. Each selected station needs only a local chain witness. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Assembly
open Relay Trade Run EvenRun Transfer Extension

def ink (s : Slide) (a : Gaps) (n : ℕ) : Ink := fun y p =>
  let k := Move.index y (axis y p.2)
  let x := axis y p.1
  if s.lookup missed a n k x then .demand else
    if s.lookup Exchange.unitGap a n k x then .single else .other

def swaps (q : Event) {s : Slide} {a : Gaps} {n : ℕ} (h : n+s.len ≤ a.length) :=
  Swap.jobs s (activeSet q h)

def jobs (q : Event) (z : Scene) := Swap.chart z.fits (swaps q z.fits)

def feasible (q : Event) (z : Scene) := ∃ i : ℕ, (z.s.frame z.i.1).port i = z.i.2 ∧
  Begin z.s (jobs q z) (ink z.s z.a z.r) z.i.1 i

def selected (p q : Event) (z : Scene) :=
  p z ∧ erased z ∧ feasible q z

variable {q : Event}
theorem permits (g : ∀ z, q z → Terminal.feasible z)
    {s : Slide} {a : Gaps} {n : ℕ} (h : n+s.len ≤ a.length) : Swap.Permits h (swaps q h) :=
  Swap.permitted (fun i e => g ⟨s,a,n,h,i⟩ (mem_filter.mp e).2)

theorem assemble (p : Event) (g : ∀ z, q z → Terminal.feasible z) : schedules (selected p q) q := by
  intro s a n h
  let f : Select := fun k i => Begin s (Swap.chart h (swaps q h)) (ink s a n) k i ∧
    ∃ x : ℕ, (s.frame k).port i = x ∧ selected p q ⟨s,a,n,h,(k,x)⟩
  let r := collect s (Swap.chart h (swaps q h)) (ink s a n) f
  have e (k i : ℕ) : (r k i).first ↔ f k i := Relay.starts (fun _ _ t => t.1)
  refine ⟨r,Relay.valid h (Swap.legal (permits g h)),?_⟩
  rintro ⟨k,x⟩
  constructor
  · rintro ⟨i,t,d⟩
    obtain ⟨y,u,v⟩ := ((e k i).mp d).2
    obtain rfl : x = y := Nat.cast_injective (R:=ℤ) (t.symm.trans u)
    exact v
  intro w
  obtain ⟨i,t,d⟩ := w.2.2
  exact ⟨i,t,(e k i).mpr ⟨d,x,t,w⟩⟩

theorem bound (L : Limit) (g : ∀ z, q z → Terminal.feasible z)
    (t : ∀ᶠ z in bulk, q z ↔ Bypass.remaining z)
    (e : ∀ᶠ z in bulk, Bypass.changed z → feasible q z) :
    7/2 + L.rate positive + Sample.neutral (Bypass.price L.rate)/2 + prob L Bypass.event ≤ L.Q := by
  refine Bypass.promised L _ _ (assemble Bypass.changed g) (fun _ v => v.2.1) g ?_ t
  filter_upwards [e,Bypass.changed_erased] with z a b
  exact ⟨fun h => h.1,fun h => ⟨h,b h,a h⟩⟩

end Assembly
end Scene
end
end HP3D.Profile
