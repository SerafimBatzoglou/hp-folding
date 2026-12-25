module

public import FccHP.Model

/-! Routing coordinates from FINITE. Axial steps and one
shortcut across a corner are FCC edges. -/
@[expose] public section
namespace FccHP.Route
variable {a b c : Site} {m n : ℤ} {A B C : Site → Prop}

def cart (x : Site) : Site := (x.1+x.2.1+x.2.2,x.2.1-x.2.2,x.1)

theorem cart_inj : Function.Injective cart := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ eq
  simp only [cart,Prod.mk.injEq] at *
  omega

theorem lattice (a : Site) : OnFCC (cart a) := by
  unfold OnFCC cart
  dsimp
  omega

abbrev Near (a b : Site) := Adj (cart a) (cart b)

theorem xstep (x y z : ℤ) : Near (x,y,z) (x+1,y,z) := by
  unfold Near Adj
  rw [show cart (x+1,y,z) - cart (x,y,z) = (1,0,1) by
    ext <;> simp [cart]]
  decide

theorem ystep (x y z : ℤ) : Near (x,y,z) (x,y+1,z) := by
  unfold Near Adj
  rw [show cart (x,y+1,z) - cart (x,y,z) = (1,1,0) by
    ext <;> simp [cart]]
  decide

theorem zstep (x y z : ℤ) : Near (x,y,z) (x,y,z+1) := by
  unfold Near Adj
  rw [show cart (x,y,z+1) - cart (x,y,z) = (1,-1,0) by
    ext <;> simp [cart]]
  decide

theorem corner (x y z : ℤ) : Near (x,y,z) (x-1,y+1,z) := by
  unfold Near Adj
  rw [show cart (x-1,y+1,z) - cart (x,y,z) = (0,1,-1) by
    ext <;> simp [cart]]
  decide

end FccHP.Route
