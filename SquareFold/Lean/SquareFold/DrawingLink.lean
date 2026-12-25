module

public import SquareFold.DrawingVertical

/-! Long and short rises between horizontal interfaces. Derive
the exact output mask of the table from the two ray guarantees. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (point)

instance (f : ℕ) : Decidable (west f) := inferInstanceAs (Decidable (f%2=1))
instance (f : ℕ) : Decidable (east f) := inferInstanceAs (Decidable (2≤f))

variable {d e R n x h : ℤ} {f g k : ℕ} {M : ℤ → Prop} {F I G J : Prop}

theorem via (p : Layer d e h x F I G J) (a : flat f) (b : flat g)
    (fi : F → west f) (ii : I → east f) (go : west g → G) (jo : east g → J)
    (room : d+e < R) (pay : p.Pays n R M k) : Route f g d e R M k :=
  .one (horizontal a b p fi ii go jo) (Or.inl a) (Or.inl b) room
    (horizontal_pays a b p fi ii go jo pay)

theorem tall_route (a : flat f) (hh : 3 ≤ h) (hd : h ≤ d) (he : h ≤ e)
    (ed : d%2=h%2) (ee : e%2=h%2) (room : d+e < R) (X : M d) (Y : M (R-e)) :
    Route f 3 d e R M (point (R-d-e)) :=
  let p := pair (tall d h hh hd ed) (tall e h hh he ee)
  via p a (by unfold flat; decide) False.elim False.elim (fun _ => trivial)
    (fun _ => trivial) room (p.basic (n := R+1) room (by omega) X Y)

theorem link_route (a : flat f) (b : flat g) (hd : 2 ≤ d) (he : 2 ≤ e)
    (ed : d%2=0) (ee : e%2=0)
    (gl : west g → west f ∨ d=2) (gr : east g → east f ∨ e=2)
    (room : d+e < R) (X : M d) (Y : M (R-e)) :
    Route f g d e R M (point (R-d-e)) :=
  let p := pair (link d hd ed (west f)) (link e he ee (east f))
  via p a b id id gl gr room (p.basic (n := R+1) room (by omega) X Y)

def risen (f D E : ℕ) := f ||| (if D=2 then 1 else 0) ||| (if E=2 then 2 else 0)

theorem risen_bits (a : flat f) (D E : ℕ) :
    flat (risen f D E) ∧ (west (risen f D E) ↔ west f ∨ D=2) ∧
      (east (risen f D E) ↔ east f ∨ E=2) := by
  unfold flat at a
  have : f=0 ∨ f=1 ∨ f=2 ∨ f=3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> unfold risen <;> split_ifs <;>
    simp_all [flat,west,east]

variable {D E U : ℕ} {r : ℤ}

theorem Request.rise (h : Request D E U d e r R M) (a : flat f) (ed : D%2=0) :
    Route f (if min D E ≥ 4 then 3 else risen f D E) d e R M (point (R-d-e)) := by
  have := h.sizes
  have := h.xSize.lower
  have := h.ySize.lower
  have := h.xSize.parity
  have := h.room
  split
  · exact tall_route (h := 4) a (by decide) (by omega) (by omega) (by omega) (by omega)
      (by omega) h.x h.y
  obtain ⟨b,w,u⟩ := risen_bits a D E
  exact link_route a b (by omega) (by omega) (by omega) (by omega)
    (fun q => (w.mp q).imp_right (fun _ => by omega))
    (fun q => (u.mp q).imp_right (fun _ => by omega)) (by omega) h.x h.y

end SquareFold.Drawing
