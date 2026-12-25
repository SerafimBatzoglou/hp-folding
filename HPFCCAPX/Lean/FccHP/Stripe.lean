module

public import FccHP.InteriorLoss
public import FccHP.RouteChart
public import Mathlib.Data.Int.Interval

/-! The black part of a complete visit in the routing basis. -/
@[expose] public section
namespace FccHP.Stack
open Route
variable {w : Word} {f : Fold w} {l a r y z x : ℤ}

def Black (f : Fold w) (x y z : ℤ) := cart (x,y,z) ∈ f.black

structure Full (f : Fold w) (l a r y z : ℤ) : Prop where
  before : l+3 ≤ a
  after : a+3 ≤ r
  same : ∀ x v, l ≤ x → x ≤ r → z-1 ≤ v → v ≤ z+1 → Black f x y v
  prev : ∀ x v, l-1 ≤ x → x ≤ a → z-1 ≤ v → v ≤ z+1 → Black f x (y+1) v
  next : ∀ x v, a ≤ x → x ≤ r+1 → z-1 ≤ v → v ≤ z+1 → Black f x (y-1) v

def directions : Finset Site :=
  {(0,1,0),(0,-1,0),(0,0,1),(0,0,-1),(1,0,0),(1,-1,0),(1,0,-1),(1,-1,-1),
    (-1,0,0),(-1,1,0),(-1,0,1),(-1,1,1)}

theorem valid_directions : ∀ d ∈ directions, cart d ∈ dirs := by decide

def pattern (L A R : ℤ) (d : Site) :=
  -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2.2 ∧ d.2.2 ≤ 1 ∧
    ((d.2.1 = 0 ∧ L ≤ d.1 ∧ d.1 ≤ R) ∨
      (d.2.1 = 1 ∧ d.1 ≤ A) ∨ (d.2.1 = -1 ∧ A ≤ d.1))

instance (L A R : ℤ) (d : Site) : Decidable (pattern L A R d) := by
  unfold pattern; infer_instance

def shape (L A R : ℤ) := directions.filter (pattern L A R)

theorem cart_add (a b : Site) : cart (a+b) = cart a + cart b := by
  ext <;> simp [cart] <;> omega

theorem Full.degree (ok : Full f l a r y z) (lo : l ≤ x) (hi : x ≤ r)
    (L A R : ℤ) (fits : ∀ d, pattern L A R d → pattern (l-x) (a-x) (r-x) d) :
    (shape L A R).card ≤ f.degree (cart (x,y,z)) := by
  let pt := fun d => cart ((x,y,z)+d)
  have inj : Function.Injective pt := cart_inj.comp (add_right_injective _)
  rw [← Finset.card_image_of_injective _ inj]
  apply Finset.card_le_card
  intro u m
  obtain ⟨d,h,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨dir,p⟩ := Finset.mem_filter.mp h
  refine Finset.mem_inter.mpr ⟨mem_star.mpr ?_,?_⟩
  · unfold pt
    rw [cart_add]
    exact adj_add (valid_directions _ dir) _
  · have avail := fits d p
    rcases avail with ⟨_,_,_,_,⟨e,_,_⟩|⟨e,_⟩|⟨e,_⟩⟩ <;>
      change Black f (x+d.1) (y+d.2.1) (z+d.2.2) <;> rw [e]
    · rw [add_zero]
      exact ok.same _ _ (by omega) (by omega) (by omega) (by omega)
    · exact ok.prev _ _ (by omega) (by omega) (by omega) (by omega)
    · exact ok.next _ _ (by omega) (by omega) (by omega) (by omega)

end FccHP.Stack
