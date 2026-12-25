module

public import SquareHP.Across

/-! A dip from y down to w between the center turns at a and b.
    Travel east. The signed offsets on the two verticals are opposite. -/
@[expose] public section
namespace SquareHP.Draw

structure Dip (x z a b w y : ℤ) : Prop where
  enter : x+10 < a
  middle : a+10 < b
  exit : b+10 < z
  depth : w+10 < y

namespace Dip
variable {x z a b w y e f : ℤ} (d : Dip x z a b w y)

def zone (x z a b w y e : ℤ) (p : Site) :=
  (((horiz x (a+e) (y+e) p ∨ vert (a+e) (w+e) (y+e) p) ∨
    horiz (a+e) (b-e) (w+e) p) ∨ vert (b-e) (w+e) (y+e) p) ∨ horiz (b-e) z (y+e) p

include d

theorem walk (h : Offset e) :
    Run (x,y+e) (z,y+e) ((z-x+2*(y-w)).toNat+1) (zone x z a b w y e) := by
  obtain ⟨_,_,_,_⟩ := d
  unfold Offset at h
  have r := Run.eastward (y+e) (show x ≤ a+e by omega)
  have s := Run.upward (a+e) (show w+e ≤ y+e by omega)
  have t := Run.eastward (w+e) (show a+e ≤ b-e by omega)
  have u := Run.upward (b-e) (show w+e ≤ y+e by omega)
  have v := Run.eastward (y+e) (show b-e ≤ z by omega)
  have m := r.connect s.reverse (by simp only [horiz,vert,Prod.ext_iff]; intros; omega)
  have n := m.connect t (by simp only [horiz,vert,Prod.ext_iff]; intros; omega)
  have k := n.connect u (by simp only [horiz,vert,Prod.ext_iff]; intros; omega)
  have g := k.connect v (by simp only [horiz,vert,Prod.ext_iff]; intros; omega)
  rw [show (z-x+2*(y-w)).toNat = (a+e-x).toNat+(y+e-(w+e)).toNat+
    (b-e-(a+e)).toNat+(y+e-(w+e)).toNat+(z-(b-e)).toNat by omega]
  exact g

theorem separate (h : Offset e) (k : Offset f) {p : Site}
    (l : zone x z a b w y e p) (r : zone x z a b w y f p) : e = f := by
  obtain ⟨_,_,_,_⟩ := d
  unfold Offset at h k
  unfold zone horiz vert at l r
  omega

theorem across {R : Site → Prop} (fits : ∀ e, Offset e → ∀ p, zone x z a b w y e p → R p) :
    Across x z y (z-x+2*(y-w)).toNat R := by
  refine ⟨zone x z a b w y,fun _ => d.walk,fits,?_,fun _ i _ j _ => d.separate i j⟩
  intro e i p g
  obtain ⟨_,_,_,_⟩ := d
  unfold Offset at i
  unfold zone horiz vert at g
  omega

end Dip
end SquareHP.Draw
