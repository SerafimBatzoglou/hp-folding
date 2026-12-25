module

public import SquareFold.DrawingLink

/-! The slide and the horizontal two-partner route use the old
interval geometry. The first partner in a double is paid by the
slide, independently of the cap test for the last partner. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (point)

variable {d e r R : ℤ} {D E U f : ℕ} {M : ℤ → Prop}

def flag (n : ℕ) := if n=2 then 2 else 0

theorem flag_rules (n : ℕ) : flat (flag n) ∧ ¬west (flag n) ∧ (east (flag n) → n=2) := by
  unfold flag flat west east
  split <;> omega

theorem slide (hf : flat f) (hd : 2 ≤ d) (he : 2 ≤ e) (ed : d%2=0) (ee : e%2=0)
    (b : 2 < d → west f) (c : east f) (eq : E=2 → e=2)
    (room : d+e < R) (oldY : M R) (x : M d) (y : M (R-e)) :
    Produces f (flag E) d e R M 4 := by
  let p := slideRight d e hd he ed ee
  obtain ⟨a,w,j⟩ := flag_rules E
  exact pair_route (via p hf a b (fun _ => c) w (eq ∘ j) room
    (p.pays_right (n := R+1) room (by omega) hd he oldY x y))

theorem partners (hf : flat f) (hd : 4 ≤ d) (he : 2 ≤ e) (par : d%2=e%2)
    (permit : e%2=1 ∨ e=2 ∨ east f ∨ 6 ≤ d)
    (hr : 2 ≤ r) (er : r%2=0) (eq : U=2 → r=2)
    (room : d+(e+r) < R) (x : M d) (y : M (R-e)) (z : M (R-(e+r))) :
    Produces f (flag U) d (e+r) R M 4 := by
  let p := (prepare (d-2) e (east f) (by omega) he (by omega)
    (permit.imp_right (fun h => h.imp_right (fun b => b.imp_right (fun _ => by omega))))).2
  obtain ⟨a,w,j⟩ := flag_rules U
  have last : M (d-2+2) := by rwa [sub_add_cancel]
  have hit := p.pays_partners (n := R+1) hr er (by omega) (by omega) last y z
  have q := via (p.partners hr er) hf a False.elim id w (eq ∘ j) (by omega) hit
  rw [sub_add_cancel] at q
  exact pair_route q

theorem Request.partners (h : Request D E U d e r R M) (hf : flat f)
    (hd : 4 ≤ D) (nz : U ≠ 0)
    (ok : E%2=1 ∨ E=2 ∨ f=2 ∨ f=3 ∨ D ≥ 6) :
    Produces f (flag U) d (e+r) R M 4 := by
  have := h.sizes
  have := h.xSize.lower
  have := h.ySize.parity
  exact Drawing.partners hf (by omega) (by omega) (by omega)
    (by unfold east; omega) (by omega) (by omega) (by omega) h.room h.x h.y h.z

end SquareFold.Drawing
