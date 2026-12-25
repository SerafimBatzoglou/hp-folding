module
public import TriAPX.Tiles

/-! A matching between adjacent intervals meets few pairs of blocks.
The sum of block indices distinguishes those pairs, and only one
pair of indices on the diagonal can occur. -/
@[expose] public section
namespace TriAPX.Code
open Finset
variable {M : Pairs} {a b c h : ℕ} {g : ℕ × ℕ}

def cell (h : ℕ) (e : ℕ × ℕ) := (e.1/h,e.2/h)
def cells (M : Pairs) (h : ℕ) := M.image (cell h)
def group (M : Pairs) (h : ℕ) (g : ℕ × ℕ) := M.filter fun e => cell h e = g

theorem cell_range (u : Split M a b c) (hg : g ∈ cells M h) :
    a/h ≤ g.1 ∧ g.1 ≤ b/h ∧ b/h ≤ g.2 ∧ g.2 ≤ c/h := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
  obtain ⟨lo,i,j,hi⟩ := u x hx
  exact ⟨Nat.div_le_div_right lo,Nat.div_le_div_right i.le,
    Nat.div_le_div_right j,Nat.div_le_div_right hi.le⟩

theorem cell_count (m : Chain M) (u : Split M a b c) (ac : a < c) (hp : 0 < h) :
    h * (cells M h).card ≤ c-a + 2*h := by
  let f (g : ℕ × ℕ) := g.1+g.2
  have inj : Set.InjOn f (↑(cells M h) : Set (ℕ × ℕ)) := by
    intro r hr s hs eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    by_cases e : x = y
    · rw [e]
    simp only [f,cell] at eq
    simp only [cell,Prod.ext_iff]
    rcases m x hx y hy e with ⟨i,j⟩|⟨i,j⟩
    · have := Nat.div_le_div_right (c := h) i.le
      have := Nat.div_le_div_right (c := h) j.le
      omega
    have := Nat.div_le_div_right (c := h) i.le
    have := Nat.div_le_div_right (c := h) j.le
    omega
  have size : (cells M h).card ≤ (Ico (a/h+b/h) (b/h+c/h+1)).card := by
    refine card_le_card_of_injOn f ?_ inj
    intro v hv
    have := cell_range u (show v ∈ cells M h from hv)
    apply mem_Ico.mpr
    unfold f
    omega
  rw [Nat.card_Ico] at size
  have x := Nat.div_le_div_right (c := h) ac.le
  have l : a/h + (cells M h).card ≤ c/h + 1 := by omega
  have t := Nat.mul_le_mul_left h l
  have lo := Nat.lt_mul_div_succ a hp
  have hi := Nat.mul_div_le c h
  rw [Nat.mul_add,Nat.mul_succ] at t
  rw [Nat.mul_succ] at lo
  omega

def residue (h : ℕ) (e : ℕ × ℕ) := (e.1%h,e.2%h)

theorem group_embed (m : Chain M) (h : ℕ) (g : ℕ × ℕ) :
    Chain ((group M h g).image (residue h)) ∧
    ((group M h g).image (residue h)).card = (group M h g).card := by
  have ord : Chain (group M h g) := fun x hx y hy =>
    m x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  apply ord.embed
  intro x hx y hy l r
  have e := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj (show (x.1/h,x.2/h) = (y.1/h,y.2/h) from e)
  have p := Nat.div_add_mod x.1 h
  have q := Nat.div_add_mod x.2 h
  rw [e₁] at p
  rw [e₂] at q
  have := Nat.div_add_mod y.1 h
  have := Nat.div_add_mod y.2 h
  unfold residue
  simp only
  omega

theorem group_short (m : Chain M) (hp : 0 < h) (g : ℕ × ℕ) :
    (group M h g).card ≤ h := by
  obtain ⟨ord,eq⟩ := group_embed m h g
  rw [←eq,←card_image_iff.mpr ord.fst]
  apply le_trans _ (card_range h).le
  apply card_le_card
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨e,_,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ hp)

end TriAPX.Code
