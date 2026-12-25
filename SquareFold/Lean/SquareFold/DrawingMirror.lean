module

public import SquareFold.DrawingTurn

/-! Reflect the occupied sites, exchange the two arms, and reverse
the order of all contact indices. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (onArms)

theorem flip_twice (f : ℕ) : Replay.flip (Replay.flip f) = f := by
  have h : Replay.flip f = 2 ∧ f=1 ∨ Replay.flip f = 1 ∧ f=2 ∨
      Replay.flip f = 7 ∧ f=6 ∨ Replay.flip f = 6 ∧ f=7 ∨ Replay.flip f = f := by
    unfold Replay.flip
    split <;> simp
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|e <;> first | rfl | rw [e,e]

theorem mirror_offset (x y : ℤ) (p : Site) :
    reflect (offset x y p) = offset (-x) y (reflect p) := by
  apply Prod.ext <;> simp only [offset,reflect]
  omega

def invert (R : ℤ) (z : ℤ × ℤ) := (R-z.2,R-z.1)

theorem invert_inj (R : ℤ) : Function.Injective (invert R) := by
  intro u v e
  simp only [invert,Prod.mk.injEq] at e
  exact Prod.ext (by omega) (by omega)

namespace Tile
variable {f g : ℕ} {d e R : ℤ} (t : Tile f g d e) (hf : valid f) (hg : valid g)

def flip (hf : valid f) (hg : valid g) : Tile (Replay.flip f) (Replay.flip g) e d where
  a := t.b.mirror
  b := t.a.mirror
  x := -t.x
  y := t.y
  startA := by simp only [Trail.mirror,t.startB,(flip_rules hf).2.1]
  startB := by simp only [Trail.mirror,t.startA,(flip_rules hf).2.2.1]
  endA := by simp only [Trail.mirror,t.endB,mirror_offset,(flip_rules hg).2.1]
  endB := by simp only [Trail.mirror,t.endA,mirror_offset,(flip_rules hg).2.2.1]
  apart i j l u v w h := t.apart j i v w l u (reflect_inj h).symm
  inA i l u := ((flip_rules hf).2.2.2 _).mpr (t.inB i l u)
  inB i l u := ((flip_rules hf).2.2.2 _).mpr (t.inA i l u)
  outA i p l u h := by
    have hp := ((flip_rules hg).2.2.2 (reflect p)).mp (by rwa [reflect_twice])
    intro eq
    apply t.outB i _ l u hp
    apply reflect_inj
    rwa [mirror_offset,reflect_twice]
  outB i p l u h := by
    have hp := ((flip_rules hg).2.2.2 (reflect p)).mp (by rwa [reflect_twice])
    intro eq
    apply t.outA i _ l u hp
    apply reflect_inj
    rwa [mirror_offset,reflect_twice]
  room p h := by
    have hp := ((flip_rules hg).2.2.2 (reflect p)).mp (by rwa [reflect_twice])
    have q := ((flip_rules hf).2.2.2 _).mpr (t.room _ hp)
    rwa [mirror_offset,reflect_twice] at q

theorem flip_place (hf : valid f) (hg : valid g) {i : ℤ}
    (room : d+e < R) (il : onArms d e R i) :
    (t.flip hf hg).place R (R-i) = reflect (t.place R i) := by
  unfold onArms at il
  unfold place
  rw [show R-(R-i)=i by omega]
  split_ifs <;> first | rfl | omega

theorem flip_pays (hf : valid f) (hg : valid g) {M : ℤ → Prop} {k : ℕ}
    (room : d+e < R) (pay : t.Pays R M k) :
    (t.flip hf hg).Pays R (fun i => M (R-i)) k := by
  obtain ⟨S,c,b⟩ := pay
  refine ⟨S.image (invert R),by rwa [Finset.card_image_of_injective _ (invert_inj R)],?_⟩
  intro z hz
  obtain ⟨u,m,rfl⟩ := Finset.mem_image.mp hz
  have p := b u m
  have a := p.fst
  have w := p.snd
  have := p.hit.fresh
  have := p.hit.sep
  unfold onArms at a w
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [invert,onArms]
  all_goals try omega
  · rw [show R-(R-u.2)=u.2 by omega]
    exact p.hit.b
  · rw [show R-(R-u.1)=u.1 by omega]
    exact p.hit.a
  rw [t.flip_place hf hg room p.snd,t.flip_place hf hg room p.fst]
  exact reflect_step (adj_symm p.hit.near)

end Tile
end SquareFold.Drawing
