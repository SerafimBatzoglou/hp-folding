module

public import SquareHP.CoreLinks

/-! A side approach rises earlier on each higher row. Ordering at
    both ends is enough to exclude crossings of the three segments. -/
@[expose] public section
namespace SquareHP.Draw

def riser (X a y h : ℤ) (p : Site) :=
  (horiz 0 a y p ∨ vert a y (y+h) p) ∨ horiz a X (y+h) p

def reflectAt (S : ℤ) (p : Site) : Site := (S-p.1,p.2)

variable {X a y h : ℤ} {p : Site}

theorem riser_run (l : 0 < a) (r : a < X) (u : 0 < h) (y : ℤ) :
    Run (0,y) (X,y+h) ((X+h).toNat+1) (riser X a y h) := by
  have f := (Run.eastward y l.le).connect (Run.upward a (show y ≤ y+h by omega))
    (by simp only [horiz,vert,Prod.ext_iff]; intros; omega)
  have t := f.connect (Run.eastward (y+h) r.le)
    (by simp only [horiz,vert,Prod.ext_iff]; intros; omega)
  rw [show (X+h).toNat = (a-0).toNat+(y+h-y).toNat+(X-a).toNat by omega]
  exact t

theorem riser_room (l : 0 < a) (r : a < X) (u : 0 < h) (v : riser X a y h p) :
    0 ≤ p.1 ∧ p.1 ≤ X ∧ y ≤ p.2 ∧ p.2 ≤ y+h ∧
      (a < p.1 → p.2 = y+h) ∧ (p.1 = X → p = (X,y+h)) := by
  unfold riser horiz vert at v
  simp only [Prod.ext_iff]
  omega

theorem riser_apart {Y b z k : ℤ} (order : b < a) (up : 0 < k)
    (low : y < z) (high : y+h < z+k)
    (s : riser X a y h p) (t : riser Y b z k p) : False := by
  unfold riser horiz vert at s t
  omega

theorem Run.reflect {x v n S} (q : Run x v n S) (w : ℤ) :
    Run (reflectAt w x) (reflectAt w v) n (fun p => S (reflectAt w p)) := by
  apply q.transform
  · intro p z e
    simp only [reflectAt,Prod.mk.injEq] at e
    exact Prod.ext (by omega) e.2
  · intro p z e
    have := unit_cases e
    apply neighbor
    simp only [reflectAt]
    omega
  intro p e
  simpa only [reflectAt,sub_sub_cancel,Prod.mk.eta] using e

end SquareHP.Draw
