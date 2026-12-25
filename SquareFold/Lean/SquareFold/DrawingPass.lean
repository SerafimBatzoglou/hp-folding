module

public import SquareFold.DrawingParity
public import SquareFold.DrawingRoot

/-! Record-to-record accounting. The unit-cap loss is a potential
on remaining length. In a sequence it survives only at the ends. -/
@[expose] public section
namespace SquareFold.Drawing
open Replay (Record)
open Opening (loss)
open Rung.Layer (point)

structure Pass (r z : Record) (R d e : ℤ) (M : ℤ → Prop) : Prop where
  left : 0 ≤ d
  right : 0 ≤ e
  room : d+e < R
  parity : d%2=e%2
  attach : ∀ {l}, Nonempty (Stack z.face (R-d-e) (fun i => M (d+i)) l) →
    ∃ k, Nonempty (Stack r.face R M k) ∧
      z.value-r.value + loss R - loss (R-d-e) + 2*l ≤ 2*(k:ℤ)

namespace Pass
variable {r z s : Record} {R d e p q : ℤ} {M : ℤ → Prop}

theorem idle (r : Record) (M : ℤ → Prop) (hr : 0 < R) : Pass r r R 0 0 M := by
  refine ⟨le_rfl,le_rfl,by omega,rfl,?_⟩
  intro l h
  simp only [sub_zero,zero_add] at h
  exact ⟨l,h,by simp⟩

theorem step (hd : 2 ≤ d) (he : 2 ≤ e) (room : d+e < R)
    (p : Produces r.face z.face d e R M (z.value-r.value)) :
    Pass r z R d e M := by
  obtain ⟨j,v,route⟩ := p
  refine ⟨by omega,by omega,room,route.parity,?_⟩
  intro l h
  refine ⟨_,route.attach h,?_⟩
  unfold point loss
  split_ifs <;> omega

theorem trans (a : Pass r z R d e M) (b : Pass z s (R-d-e) p q (fun i => M (d+i))) :
    Pass r s R (d+p) (e+q) M := by
  have := a.room
  have := b.room
  have := a.parity
  have := b.parity
  refine ⟨add_nonneg a.left b.left,add_nonneg a.right b.right,by omega,by omega,?_⟩
  intro l tail
  rw [show R-(d+p)-(e+q)=R-d-e-p-q by omega] at tail ⊢
  simp only [add_assoc] at tail
  obtain ⟨m,middle,g⟩ := b.attach tail
  obtain ⟨k,outer,h⟩ := a.attach middle
  exact ⟨k,outer,by omega⟩

theorem cover (hr : 0 < R) (h : Replay.covers r z = true) : Pass r z R 0 0 M := by
  simp only [Replay.covers,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨le_rfl,le_rfl,by omega,rfl,?_⟩
  intro l tail
  simp only [sub_zero,zero_add] at tail ⊢
  obtain ⟨t⟩ := tail
  exact ⟨l,⟨.forget h.2 le_rfl t⟩,by omega⟩

end Pass
end SquareFold.Drawing
