module

public import SquareFold.Rules

/-! All guards, prices and ray promises survive replacement of the
compressed spacings by their actual physical values. -/
@[expose] public section
namespace SquareFold.Circle.Extends
open Rung Rule

variable {z t : Data} (w : Extends z t) {r : Mask} {k : Rule}

theorem odd {x y u v : ℤ} (l : 0 < x → Stretch x u)
    (m : 0 < y → Stretch y v) (g : oddArm x y) : oddArm u v := by
  obtain ⟨a,b,c,d⟩ := g
  obtain ⟨_,_,_,_⟩ := l (by omega)
  obtain ⟨_,_,_,_⟩ := m (by omega)
  unfold oddArm
  omega

theorem partner {x y v x' y' v' : ℤ} {p : Prop}
    (a : Stretch x x') (b : 0 < y → Stretch y y') (c : 0 < v → Stretch v v')
    (g : plus x y v p) : plus x' y' v' p := by
  obtain ⟨_,_,_,opts,_,_⟩ := g
  obtain ⟨_,_,_,_⟩ := a
  obtain ⟨_,_,_,_⟩ := b (by omega)
  obtain ⟨_,_,_,_⟩ := c (by omega)
  refine ⟨by omega,by omega,by omega,?_,by omega,by omega⟩
  rcases opts with h|h|h|h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

include w

theorem guards (ok : Rule.valid r z k) : Rule.valid r t k := by
  obtain ⟨_,_,_,_⟩ := w.d
  obtain ⟨_,_,_,_⟩ := w.e
  cases k <;> simp only [Rule.valid,evenPair] at ok ⊢
  · omega
  · exact odd (fun _ => w.d) (fun _ => w.e) ok
  · omega
  · obtain ⟨_,_,_,_,a,b⟩ := ok
    exact ⟨by omega,by omega,by omega,by omega,fun _ => a (by omega),fun _ => b (by omega)⟩
  · exact ⟨by have := ok.1; omega,fun _ => ok.2.1 (by omega),ok.2.2⟩
  · exact ⟨by have := ok.1; omega,ok.2.1,fun _ => ok.2.2 (by omega)⟩
  · exact ⟨ok.1,odd w.a w.b ok.2.1,by have := ok.2.2; omega⟩
  · exact ⟨ok.1,odd w.c w.f ok.2.1,by have := ok.2.2; omega⟩
  · exact ⟨ok.1,ok.2.1,odd w.a w.b ok.2.2.1,odd w.c w.f ok.2.2.2⟩
  · exact partner w.d w.c w.f ok
  · exact partner w.e w.a w.b ok

theorem price (k : Rule) : bonus z k = bonus t k := by
  cases k <;> simp only [bonus,w.d.price,w.e.price]

theorem rays (r : Mask) (k : Rule) :
    ((out r z k).rays.left → (out r t k).rays.left) ∧
    ((out r z k).rays.right → (out r t k).rays.right) := by
  cases k <;> simp only [out,mask,fresh,w.d.one,w.e.one,w.d.two,w.e.two] <;>
    try exact ⟨id,id⟩
  · exact ⟨id,fun h => (w.f (by omega)).two.mp h⟩
  · exact ⟨fun h => (w.b (by omega)).two.mp h,id⟩

end SquareFold.Circle.Extends
