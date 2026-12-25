module

public import SquareHP.Vertex
public import Mathlib.Data.Finset.Prod

/-! A discrete exterior estimate. To bound the number of sites incident on
    nonzero faces one only needs two finite coordinate projections. -/
@[expose] public section
namespace SquareHP.Flux

def Vanish (F : Site → ℤ) : Prop :=
  ∃ L : ℤ, ∀ z, L ≤ z.1 ∨ L ≤ z.2 → F z = 0

def Supported (F : Site → ℤ) (S : Finset Site) : Prop :=
  ∀ x y, Adj x y → jump F x y ≠ 0 → x ∈ S ∧ y ∈ S

theorem vanish_edge (x y : Site) : Vanish (edge x y) := by
  refine ⟨max x.1 (max x.2 y.2),fun z hz => ?_⟩
  unfold edge
  split_ifs <;> omega

theorem Vanish.combine {F G : Site → ℤ} (f : Vanish F) (g : Vanish G)
    (op : ℤ → ℤ → ℤ) (zero : op 0 0 = 0) : Vanish (fun z => op (F z) (G z)) := by
  obtain ⟨a,ha⟩ := f
  obtain ⟨b,hb⟩ := g
  refine ⟨max a b,fun z hz => ?_⟩
  change op (F z) (G z) = 0
  rw [ha z (by omega),hb z (by omega)]
  exact zero

variable {F : Site → ℤ} {S : Finset Site}

theorem Vanish.cross_above (v : Vanish F) {z : Site} (ne : F z ≠ 0) :
    ∃ y, jump F (z.1,y) (z.1+1,y) ≠ 0 := by
  by_contra! h
  have same (y : ℤ) : F (z.1,y) = F (z.1,y-1) := by
    simpa [jump,left,south,sub_eq_zero] using h y
  have all (n : ℕ) : F (z.1,z.2+n) = F z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [same,show z.2 + (↑(n+1):ℤ) - 1 = z.2+n by omega,ih]
  obtain ⟨L,u⟩ := v
  exact ne ((all (L-z.2).toNat).symm.trans (u _ (Or.inr (by simp; omega))))

theorem Vanish.cross_right (v : Vanish F) {z : Site} (ne : F z ≠ 0) :
    ∃ x, jump F (x,z.2) (x,z.2+1) ≠ 0 := by
  by_contra! h
  have same (x : ℤ) : F (x-1,z.2) = F (x,z.2) := by
    simpa [jump,left,west,sub_eq_zero] using h x
  have all (n : ℕ) : F (z.1+n,z.2) = F z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← same,show z.1 + (↑(n+1):ℤ) - 1 = z.1+n by omega,ih]
  obtain ⟨L,u⟩ := v
  exact ne ((all (L-z.1).toNat).symm.trans (u _ (Or.inl (by simp; omega))))

def envelope (S : Finset Site) : Finset Site := S.image Prod.fst ×ˢ S.image Prod.snd

theorem envelope_card (S : Finset Site) : (envelope S).card ≤ S.card^2 := by
  rw [envelope,Finset.card_product,pow_two]
  exact Nat.mul_le_mul Finset.card_image_le Finset.card_image_le

theorem left_corner {x y : Site} (h : Adj x y) :
    ((left x y).1 = x.1 ∨ (left x y).1+1 = x.1) ∧
    ((left x y).2 = x.2 ∨ (left x y).2+1 = x.2) := by
  rcases unit_cases h with e|e|e|e <;> simp [left,south,west,e.1,e.2] <;>
    split_ifs <;> simp_all

theorem incident (v : Vanish F) (s : Supported F S) {x y : Site} (h : Adj x y)
    (ne : F (left x y) ≠ 0) : x ∈ envelope S := by
  obtain ⟨l,r⟩ := left_corner h
  obtain ⟨t,ht⟩ := v.cross_above ne
  obtain ⟨u,hu⟩ := v.cross_right ne
  have hor (a b : ℤ) : Adj (a,b) (a+1,b) := by simp [Adj,dirs,Prod.mk_sub_mk]
  have ver (a b : ℤ) : Adj (a,b) (a,b+1) := by simp [Adj,dirs,Prod.mk_sub_mk]
  obtain ⟨t₁,t₂⟩ := s _ _ (hor _ _) ht
  obtain ⟨u₁,u₂⟩ := s _ _ (ver _ _) hu
  apply Finset.mem_product.mpr
  constructor
  · apply Finset.mem_image.mpr
    rcases l with e|e
    · exact ⟨_,t₁,e⟩
    · exact ⟨_,t₂,e⟩
  · apply Finset.mem_image.mpr
    rcases r with e|e
    · exact ⟨_,u₁,e⟩
    · exact ⟨_,u₂,e⟩

end SquareHP.Flux
