module

public import HP3D.SixBonds

/-! Translate the full geometric credit into the bridge optimizer's contact score, including the final outgoing P run. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts Pads
noncomputable section
namespace Sweep

variable {t : Sample} {B L P W w s : ℕ} {f : Bool} {b : Gaps} {F : FaceRows (Fin t.n) t}

theorem bridge_score {k n r : ℕ} {x y : Cell} {D : Finset Site} {S : Set Cell}
    (h : Lower.Placed b S x y k D) (g : ∀ v ∈ S, x 2 ≤ v 2 ∧ v 2 ≤ y 2)
    (e : k+1+1 ≤ budget n (b++[r])) :
    volume D + 2*positives (b++[r]) ≤ 2*value n (b++[r]) + 2*(b++[r]).length := by
  obtain ⟨p,u,d⟩ := h.fit n r g e
  have y := volume_mono d
  rw [volume_shift] at y
  have z := volume_score (u.route.toRoute.walk u.span)
  rw [h_body,walk_hits] at z
  have := runs_body (b++[r])
  have := le_value u
  omega

variable {a : Gaps} {G : FaceRows (Fin t.n) t} {k j : ℕ}

theorem budget_fit (h : Setup F false B L P W w s b) (g : Setup G true B L P W w s a)
    (z : 40 ≤ t.n) (l : t.len=2*(t.n*B)) :
    turns G+3+turns F+1+1 ≤ budget t.n t.block := by
  have := h.turns
  have := g.turns
  have d := t.positive
  have u := Nat.mul_le_mul_right t.len z
  rw [budget,t.length,add_mul,one_mul]
  omega

theorem deduction (h : Setup F false B L P W w s b) (g : Setup G true B L P W w s a)
    (l : t.len=2*(t.n*B)) (e : t.block = a.reverse++[k]++b++[j]) :
    t.block.length ≤ Prism.chains F + Prism.chains G + positives t.block + 8*(t.n*P) := by
  have := h.bonds
  have := g.bonds
  have r : positives a.reverse=positives a := (Parse.oriented true a).2.1
  rw [t.length,e,positives_add,positives_add,positives_add,r]
  omega

end Sweep
end

end Tiles

end HP3D.Profile.Runs
