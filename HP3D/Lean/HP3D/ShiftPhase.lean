module

public import HP3D.ShiftPatterns

/-! The first failure is an anchored deletion, with both forward neighbors retained. Distinct lengths, partners and transfer types cannot claim it. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Bypass
open Run Terminal Trade EvenRun Extension Transfer Way

theorem phase : ∀ᶠ z in bulk, ∀ c, Pattern c z → shiftable z := by
  filter_upwards [late_iff,late_no_head,anchored,below.via head,clear_erased,Exchange.single_no,
    below.via erased_miss,slant.via erased_miss,after_below] with z a b e u v q d t m c h
  have l := a.mpr (prefix_pair h.bound h.start)
  have x := first_empty h
  have j := e ⟨l,u.mpr ⟨h.single,x⟩⟩
  rw [show p (low z) = slant.go z from m] at x
  exact ⟨v j (q h.single).1,⟨mt d (Exchange.single_info h.single).2.1,
    fun y => x (reserve (t y))⟩,b l,j⟩

theorem allowed : ∀ᶠ z in bulk, event z → shiftable z := by
  filter_upwards [decode,phase] with z a b
  rintro ⟨c,e,h⟩
  exact b c (a c e h)

theorem different : ∀ᶠ z in bulk, event z → ¬Transfer.event z := by
  filter_upwards [decode,Transfer.decode] with z a b
  rintro ⟨c,e,h⟩ ⟨n,f,u⟩
  have v := b n f u
  exact (Exchange.single_info (a c e h).single).2.1 (prefix_pair f v.middle).1

theorem partner : ∀ᶠ z in bulk, ∀ c, Pattern c z → c.2 = decide (D (next z)) := by
  filter_upwards [long_partner] with z a c h
  cases e : c.2
  · exact decide_eq_false (fun v => a v (h.short e)) |>.symm
  exact (decide_eq_true (h.longer e).1).symm

def key (z : Scene) : Code := if h : event z then h.choose else (0,false)
theorem index : ∀ᶠ z in bulk, ∀ c ∈ codes, opportunity c z → c = key z := by
  filter_upwards [Transfer.unique,partner,decode] with z d a b c g t
  have u : event z := ⟨c,g,t⟩
  rw [key,dite_eq_left u]
  have p := b c g t
  have r := b u.choose u.choose_spec.1 u.choose_spec.2
  exact Prod.ext (d _ p.bound _ r.bound p.start r.start) ((a _ p).trans (a _ r).symm)

end Bypass
end Scene
end
end HP3D.Profile
