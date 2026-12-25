module

public import HP3D.Candidates

/-! Payments to actual first and second deletions, including relocated partners. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

def fare (m : Move) (z : Scene) :=
  Fund.money (Release.losses z.fits) (Release.saves z.fits) (z.i,(m.go z).i)

theorem fare_pos (m : Move) (z : Scene) : 0 ≤ fare m z := Fund.money_nonneg ..

theorem fixed_fare (m : Move) : Fixed (fare m) :=
  ⟨2,by norm_num,fun z => by rw [abs_of_nonneg (fare_pos m z)]; exact money_le ..⟩

theorem bill (m : Move) : ∀ᶠ z in bulk, erased z → erased (m.go z) →
    fare m z = Fund.capacity (Release.saves z.fits) z.i (m.go z).i := by
  filter_upwards [interior,m.via interior] with z u v a b
  have d : z.i ∈ Release.losses z.fits ∧ (m.go z).i ∈ Release.losses z.fits :=
    ⟨mem_filter.mpr ⟨grid_mem.mpr (index_ok u),.inr a⟩,
      mem_filter.mpr ⟨grid_mem.mpr (index_ok v),.inr b⟩⟩
  exact ite_eq_left d

theorem saved : ∀ᶠ z in bulk, z.i ∈ Release.saves z.fits ↔ erased z ∧ S z := by
  filter_upwards [interior] with z d
  rw [Release.saves,mem_filter,and_iff_right (grid_mem.mpr (index_ok d)),
    Release.singly,and_iff_right d]
  rfl

theorem vertical_pay : ∀ᶠ z in bulk, erased z → erased (below.go z) →
    1 + (if S z ∧ S (below.go z) then (1:ℝ) else 0) ≤ fare below z := by
  filter_upwards [bill below,saved,below.via saved,below_eq,interior] with z b u v h d a c
  rw [b a c,← and_iff_right a (b:=S z),← and_iff_right c (b:=S (below.go z)),← u,← v]
  simp only [Move.go,h]
  exact Fund.straight_bound _ d

theorem slant_pay : ∀ᶠ z in bulk, erased z → erased (slant.go z) →
    S z ∨ ¬S (slant.go z) → 1 ≤ fare slant z := by
  filter_upwards [bill slant,saved,slant.via saved,slant_eq,interior] with z b u v h d a c p
  rw [b a c]
  have g : z.i ∈ Release.saves z.fits ∨ (slant.go z).i ∉ Release.saves z.fits :=
    p.imp (fun e => u.mpr ⟨a,e⟩) (fun e t => e (v.mp t).2)
  simp only [Move.go,h] at g ⊢
  exact Fund.diag_bound _ d g

theorem opposite_pay (w : Way) : ∀ᶠ z in bulk,
    erased z → erased ((other w).go z) → 1 ≤ fare (other w) z := by
  filter_upwards [bill (other w),other_eq w,deep] with z b h d a c
  rw [b a c]
  simp only [Move.go,h]
  exact Fund.opposite_bound _ d w

open Way
theorem edge_eq (L : Limit) : mean L edge =
    2*(mean L (fare below) + mean L (fare slant)) +
      (mean L (fare (other flat)) + mean L (fare (other tilt)) + mean L (fare (other high))) := by
  have b := (fixed_fare below).add (fixed_fare slant)
  have c := (fixed_fare (other flat)).add (fixed_fare (other tilt))
  have d := c.add (fixed_fare (other high))
  rw [congr L edge_fixed ((b.scale 2).add d) (by
    filter_upwards [below_eq,slant_eq,other_eq flat,other_eq tilt,other_eq high] with z e f g h i
    simp only [edge,Fund.share,fare,Move.go,e,f,g,h,i])]
  rw [add L (b.scale 2) d,scale L b 2,add L (fixed_fare below) (fixed_fare slant),
    add L c (fixed_fare _),add L (fixed_fare _) (fixed_fare _)]

end Scene
end
end HP3D.Profile
