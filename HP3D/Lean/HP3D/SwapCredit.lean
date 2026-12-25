module

public import HP3D.SwapTips

/-! A strengthened physical certificate adds ordered contacts to the ledger without changing its retained-site requirements. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Swap
variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {x u : ℤ} {t : Tier} {q : Token}

open Endcap

def Reward (h : r+s.len ≤ a.length) (p : Ix → Prop) (n : ℕ) := ∃ B,
  credit (Profile.segment a r s.len) B + 117520*(n:ℤ) ≤
    10*gain 6 (Profile.segment a r s.len) + 176280 ∧
  s.plane \ (remain h p).image old ⊆ B ∧ ∀ i ∈ moving h p, moved i ∈ B \ s.plane

theorem reward (h : r+s.len ≤ a.length) {I : Finset Ix} (v : ∀ z ∈ I, Ready h z) :
    Reward h (back h) (4*I.card) := by
  obtain ⟨B,c,b,m⟩ := earns (permitted v)
  refine ⟨B \ I.image tipAt,?_,?_,?_⟩
  · have g := count_edges (s:=s) (I:=I) (fun z e => (v z e).inner) (tips v m) (neighbors v b)
    unfold credit at *
    omega
  · intro z e
    obtain ⟨l,f⟩ := mem_sdiff.mp e
    rw [s.plane_eq] at l
    obtain ⟨i,v,rfl⟩ := mem_image.mp l
    have n : ¬ (Release.removed h i ∧ ¬back h i) :=
      fun w => f (mem_image_of_mem old (mem_filter.mpr ⟨mem_filter.mpr ⟨v,w.1⟩,w.2⟩))
    have g : s.band i.2 := by
      by_contra t
      apply n
      refine ⟨.inl t,?_⟩
      rintro ⟨_,p|p⟩
      · exact t p.1.1.1
      exact t p.1.1
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · exact present h b (grid_mem.mp v).1 g fun w =>
        not_not.mp fun u => n ⟨.inr w,u⟩
    intro t
    obtain ⟨j,_,p⟩ := mem_image.mp t
    exact moved_not s (Fund.diag j) (by change tipAt j ∈ _; rwa [p,s.plane_eq])
  intro i f
  have x := distinct v f
  obtain ⟨e,n⟩ := mem_filter.mp f
  obtain ⟨l,g,v,d⟩ := mem_filter.mp e
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨displaced_at h b (grid_mem.mp l).1 (inner_ok g) v n d,x⟩,moved_not _ _⟩


end Swap
end
end HP3D.Lower.Patch
