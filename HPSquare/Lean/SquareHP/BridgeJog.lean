module

public import SquareHP.MountedMobile

/-! A horizontal path at two levels with a vertical segment at
    each transition. This is symmetric in the sign of the jog. -/
@[expose] public section
namespace SquareHP.Draw

def sideLine (x a b : ℤ) (p : Site) := p.1 = x ∧ Between a b p.2

def jogSites (a b x z y t : ℤ) (p : Site) :=
  (((horiz a x y p ∨ sideLine x y t p) ∨ horiz x z t p) ∨ sideLine z y t p) ∨ horiz z b y p

theorem Run.upright (x a b : ℤ) :
    Run (x,a) (x,b) ((b-a).natAbs+1) (sideLine x a b) := by
  apply (Run.bar a b x).transform Prod.swap (fun _ _ eq => by simpa using congrArg Prod.swap eq)
  · intro u v e
    have := unit_cases e
    apply neighbor
    dsimp
    omega
  exact fun _ h => h

variable {a b x z y t : ℤ}

theorem jog_run (l : a < x) (c : x < z) (w : z < b) (y t : ℤ) :
    Run (a,y) (b,y) ((b-a).toNat+2*(t-y).natAbs+1) (jogSites a b x z y t) := by
  have s := (Run.eastward y l.le).connect (Run.upright x y t)
    (by simp only [horiz,sideLine,Prod.ext_iff]; intros; omega)
  have f := s.connect (Run.eastward t c.le)
    (by simp only [horiz,sideLine,Prod.ext_iff]; intros; omega)
  have h := f.connect (Run.upright z y t).reverse
    (by simp only [horiz,sideLine,Prod.ext_iff]; intros; omega)
  have k := h.connect (Run.eastward y w.le)
    (by simp only [horiz,sideLine,Prod.ext_iff]; intros; omega)
  rw [show (b-a).toNat+2*(t-y).natAbs =
    (x-a).toNat+(t-y).natAbs+(z-x).toNat+(t-y).natAbs+(b-z).toNat by omega]
  exact k

theorem jog_room {p : Site} (l : a < x) (c : x < z) (w : z < b)
    (h : jogSites a b x z y t p) :
    a ≤ p.1 ∧ p.1 ≤ b ∧ Between y t p.2 ∧
    (x < p.1 ∧ p.1 < z → p.2 = t) ∧ (p.1 < x ∨ z < p.1 → p.2 = y) := by
  simp only [jogSites,horiz,sideLine,Between] at h
  unfold Between
  omega

end SquareHP.Draw
