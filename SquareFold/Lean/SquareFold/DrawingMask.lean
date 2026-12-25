module

public import SquareFold.DrawingRise

/-! A compressed length can conceal a longer rise with additional
clear rays. Discard the extra guarantees at the last tile. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

variable {d e R : ℤ} {f g h k : ℕ} {M : ℤ → Prop}

def Subface (h g : ℕ) : Prop :=
  (flat h ∧ flat g ∧ (west h → west g) ∧ (east h → east g)) ∨ h = g

theorem Subface.rules (b : Subface h g) (v : valid g) :
    valid h ∧ left h = left g ∧ right h = right g ∧ ∀ p, free h p → free g p := by
  rcases b with ⟨u,w,l,r⟩|rfl
  · refine ⟨Or.inl u,(flat_left u).trans (flat_left w).symm,
      (flat_right u).trans (flat_right w).symm,fun p => ?_⟩
    rw [flat_free u,flat_free w]
    exact fun q => q.imp_right fun a => ⟨a.1,a.2.imp (fun c => ⟨l c.1,c.2⟩)
      (fun c => ⟨r c.1,c.2⟩)⟩
  exact ⟨v,rfl,rfl,fun _ => id⟩

def Tile.trim (t : Tile f g d e) (v : valid g) (b : Subface h g) : Tile f h d e where
  a := t.a
  b := t.b
  x := t.x
  y := t.y
  startA := t.startA
  startB := t.startB
  endA := by rw [(b.rules v).2.1,t.endA]
  endB := by rw [(b.rules v).2.2.1,t.endB]
  apart := t.apart
  inA := t.inA
  inB := t.inB
  outA i p l u q := t.outA i p l u ((b.rules v).2.2.2 p q)
  outB i p l u q := t.outB i p l u ((b.rules v).2.2.2 p q)
  room p q := t.room p ((b.rules v).2.2.2 p q)

theorem Route.trim (q : Route f g d e R M k) (b : Subface h g) : Route f h d e R M k := by
  induction q with
  | one t i o room pay =>
    apply Route.one (t.trim o b) i (b.rules o).1 room
    obtain ⟨S,c,m⟩ := pay
    exact ⟨S,c,fun z hz => ⟨(m z hz).fst,(m z hz).snd,(m z hz).hit⟩⟩
  | join a _ _ ih => exact a.join (ih b)

end SquareFold.Drawing
