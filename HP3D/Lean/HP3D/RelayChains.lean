module

public import HP3D.RelayPermit

/-! Certified donor chains and compatible pairs. We can activate all complete ordinary chains, even those with no final borrower. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Relay

inductive Chain (s : Slide) (b : Chart) (m : Ink) : ℕ → ℕ → Role → Prop
  | start {k i} : Permit s b m k i .start → Chain s b m k i .start
  | step {k i w l j u} : Permit s b m k i w → Chain s b m l j u →
      color k = color l → pathAt s l j = pathAt s k i + w.origin →
      u ∈ w.donor → u.ordinary → Chain s b m k i w

structure Head (s : Slide) (b : Chart) (m : Ink) (k i : ℕ) (w : Role) : Prop where
  routed : Chain s b m k i w
  next : ∃ t, Role.pairs w t ∧ Permit s b m k (i+1) t

def Begin (s : Slide) (b : Chart) (m : Ink) (k i : ℕ) := ∃ w, Head s b m k i w

variable {s : Slide} {b : Chart} {m : Ink} {k i l j : ℕ} {w u : Role}

theorem Chain.permit (q : Chain s b m k i w) : Permit s b m k i w := by
  cases q <;> assumption

theorem Head.first (q : Head s b m k i w) : w.first := by
  obtain ⟨_,d,_⟩ := q.next
  exact Role.pair_first d

theorem minus_step (s : Slide) (k i : ℕ) :
    pathAt s k i = pathAt s k (i+1) + (-1,0) := by
  rw [path_linear s k i,add_assoc]
  simp

theorem Chain.along (q : Chain s b m k i w) (v : w.relay)
    (h : Permit s b m k (i+1) u) (d : u.needs) : Chain s b m k (i+1) u := by
  have a : u.origin = (-1,0) ∧ w ∈ u.donor ∧ w.ordinary := by
    rcases v with rfl|rfl <;> rcases d with rfl|rfl|rfl|rfl <;>
      simp [Role.origin,Role.donor,Role.ordinary]
  exact .step h q rfl (by rw [a.1,← minus_step]) a.2.1 a.2.2

theorem Chain.draw (q : Chain s b m l j .finish) (h : Permit s b m k i .draw)
    (e : Swap.links s k i l j) : Chain s b m k i .draw :=
  .step h q e.1 e.2.symm (by simp [Role.donor]) (.inr (.inr rfl))

abbrev Select := ℕ → ℕ → Prop
variable {f : Select}
def Active (s : Slide) (b : Chart) (m : Ink) (f : Select) (k i : ℕ) (w : Role) :=
  (w.ordinary ∧ Chain s b m k i w) ∨ (f k i ∧ Head s b m k i w) ∨
    ∃ j u, i = j+1 ∧ f k j ∧ Head s b m k j u ∧ Role.pairs u w ∧ Permit s b m k i w

theorem Active.permit (q : Active s b m f k i w) : Permit s b m k i w := by
  rcases q with ⟨_,a⟩|⟨_,a⟩|⟨_,_,_,_,_,_,a⟩
  · exact a.permit
  · exact a.routed.permit
  exact a

theorem Active.head (q : Active s b m f k i w) (e : w.first) : f k i ∧ Head s b m k i w := by
  rcases q with ⟨a,_⟩|a|⟨_,_,_,_,_,v,_⟩
  · rcases a with rfl|rfl|rfl <;> simp [Role.first] at e
  · exact a
  rcases Role.pair_second v with rfl|rfl <;> simp [Role.first] at e

theorem Active.tail (q : Active s b m f k i w) (e : w.second) :
    ∃ j u, i = j+1 ∧ f k j ∧ Head s b m k j u ∧ Role.pairs u w := by
  rcases q with ⟨a,_⟩|⟨_,a⟩|⟨j,u,x,g,y,v,_⟩
  · rcases a with rfl|rfl|rfl <;> simp [Role.second] at e
  · rcases a.first with rfl|rfl|rfl <;> simp [Role.second] at e
  exact ⟨j,u,x,g,y,v⟩

end Relay
end
end HP3D.Lower.Patch
