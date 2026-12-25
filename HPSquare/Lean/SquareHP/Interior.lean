module

public import SquareHP.Box
public import Mathlib.Data.Int.Interval

/-! Open lattice sites with nonzero surrounding face values belong to
    the strict interior of any box containing all nonzero jumps. -/
@[expose] public section
namespace SquareHP

namespace Box
variable (B : Box)

def core := Finset.Ioo B.x0 B.x1 ×ˢ Finset.Ioo B.y0 B.y1

@[simp] theorem mem_core {x : Site} : x ∈ B.core ↔ B.Inner x := by
  simp [core,Inner,and_assoc]

theorem capacity {X : Finset Site} (nonempty : X.Nonempty) (sub : X ⊆ B.core) :
    1 ≤ B.width-1 ∧ 1 ≤ B.height-1 ∧ (X.card : ℤ) ≤ (B.width-1)*(B.height-1) := by
  obtain ⟨x,hx⟩ := nonempty
  have p := B.mem_core.mp (sub hx)
  unfold Inner at p
  unfold width height
  have c : (X.card : ℤ) ≤ B.core.card := Int.ofNat_le.mpr (Finset.card_le_card sub)
  rw [core,Finset.card_product,Nat.cast_mul,Int.card_Ioo_of_lt B.x0 B.x1 (by omega),
    Int.card_Ioo_of_lt B.y0 B.y1 (by omega)] at c
  exact ⟨by omega,by omega,c⟩

end Box

namespace Flux
variable {F : Site → ℤ} {S : Finset Site} {x y : Site} {B : Box}

def Clear (F : Site → ℤ) (x : Site) : Prop := ∀ z, Adj x z → jump F x z = 0

theorem Supported.clear (s : Supported F S) (out : x ∉ S) : Clear F x :=
  fun _ adj => by_contra fun ne => out (s _ _ adj ne).1

theorem Clear.surround (h : Clear F x) :
    F (west x) = F x ∧ F (south x) = F x ∧ F (south (west x)) = F x := by
  have a := h (east x) (by simp [Adj,dirs,east,Prod.ext_iff])
  have b := h (north x) (by simp [Adj,dirs,north,Prod.ext_iff])
  have c := h (west x) (by simp [Adj,dirs,west,Prod.ext_iff])
  have nx : ¬x.1 < x.1-1 := by omega
  simp [nx,jump,left,east,north,west,south,sub_eq_zero] at a b c ⊢
  exact ⟨b,a.symm,c.trans b⟩

theorem Clear.at_left (h : Clear F x) (a : Adj x y) : F (left x y) = F x := by
  obtain ⟨p,q,r⟩ := h.surround
  have eq : y = east x ∨ y = north x ∨ y = west x ∨ y = south x := by
    have := unit_cases a
    simp only [east,north,west,south,Prod.ext_iff]
    omega
  have nx : ¬x.1 < x.1-1 := by omega
  have ny : ¬x.2 < x.2-1 := by omega
  rcases eq with rfl|rfl|rfl|rfl <;> simp [nx,ny,left,east,north,south,west] at p q r ⊢
  all_goals assumption

theorem Clear.trans (h : Clear F x) (g : Clear F y) (a : Adj x y) : F x = F y :=
  (h.at_left a).symm.trans ((sub_eq_zero.mp (h _ a)).trans (g.at_left (adj_symm a)))

theorem face_box (v : Vanish F) (s : Supported F S) (incl : ∀ u ∈ S, B.Has u)
    (ne : F x ≠ 0) :
    B.x0 ≤ x.1 ∧ x.1 < B.x1 ∧ B.y0 ≤ x.2 ∧ x.2 < B.y1 := by
  obtain ⟨u,hu⟩ := v.cross_above ne
  obtain ⟨t,ht⟩ := v.cross_right ne
  have hor (a b : ℤ) : Adj (a,b) (a+1,b) := by simp [Adj,dirs,Prod.mk_sub_mk]
  have ver (a b : ℤ) : Adj (a,b) (a,b+1) := by simp [Adj,dirs,Prod.mk_sub_mk]
  obtain ⟨l,r⟩ := s _ _ (hor _ _) hu
  obtain ⟨b,d⟩ := s _ _ (ver _ _) ht
  exact ⟨(incl _ l).1, (incl _ r).2.1, (incl _ b).2.2.1,(incl _ d).2.2.2⟩

theorem inner_box (v : Vanish F) (s : Supported F S) (incl : ∀ u ∈ S, B.Has u)
    (c : Clear F x) (ne : F x ≠ 0) : B.Inner x := by
  obtain ⟨p,q,_⟩ := c.surround
  have a := face_box v s incl ne
  have b := face_box v s incl (show F (west x) ≠ 0 by rwa [p])
  have d := face_box v s incl (show F (south x) ≠ 0 by rwa [q])
  simp only [west,south] at b d
  unfold Box.Inner
  omega

end Flux
end SquareHP
