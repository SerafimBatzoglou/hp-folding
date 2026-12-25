module

public import HP3D.StripShift

/-! Check exactly which retained H sites are in the required three-site bars. All remaining retained sites provide the advertised extra set. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour
noncomputable section

def rail (z : ℕ) := bit (pin 0 z) ||| bit (pin 1 z) ||| bit (pin 2 z)

def rails : ℕ → ℕ
  | 0 => 0
  | n+1 => rails n ||| rail n

theorem rail_marks (z : ℕ) : marks (rail z) = spine z 1 := by
  simp only [rail,join_marks,single_mark,atSite,
    pin_point (x:=0) (by decide),pin_point (x:=1) (by decide),
    pin_point (x:=2) (by decide)]
  ext u
  constructor
  · intro h
    simp only [mem_union,mem_singleton] at h
    rcases h with (rfl|rfl)|rfl <;> simp [spine_mem]
  intro h
  obtain ⟨p,rfl⟩ := spine_site h
  rw [spine_mem] at h
  simp only [mem_union,mem_singleton,site_injective.eq_iff]
  have a : p 0=0 ∨ p 0=1 ∨ p 0=2 := by omega
  rcases a with e|e|e
  · exact .inl (.inl (extCell (by simp [e]) (by simp [h.2.2.1]) (by simp; omega)))
  · exact .inl (.inr (extCell (by simp [e]) (by simp [h.2.2.1]) (by simp; omega)))
  exact .inr (extCell (by simp [e]) (by simp [h.2.2.1]) (by simp; omega))

theorem rails_marks (n : ℕ) : marks (rails n) = spine 0 n := by
  induction n with
  | zero => simp [marks,rails,spine]
  | succ n ih => rw [rails,join_marks,ih,rail_marks,spine_add,zero_add]

variable {E n x y : ℕ}

theorem marks_off (g : E &&& rails n = 0) : Disjoint (marks E) (spine 0 n) := by
  rw [← rails_marks]
  apply disjoint_left.mpr
  intro u a b
  obtain ⟨i,h,rfl⟩ := marked.mp a
  exact Set.disjoint_left.mp (clean g) ((atPoint ..).mpr h)
    ((atPoint ..).mpr (at_mark.mp b))

theorem extra_marks (e : E < bit (429*n)) (g : E &&& rails n = 0) :
    Extra 0 n (marks E) := by
  intro u a
  obtain ⟨i,h,rfl⟩ := marked.mp a
  have v := visible i
  have t : point i 2 < 0+(n:ℤ) := by
    have := limit_bit e h
    simp [point]; omega
  refine ⟨_,rfl,v.2.2.2,t,v.2.2.1,?_⟩
  by_contra! d
  have := v.2.2.1
  exact disjoint_left.mp (marks_off g) a
    (spine_mem.mpr ⟨by omega,by omega,by omega,v.2.2.2,t⟩)

def facing (x y : ℕ) : Prop :=
  (x=0 ∧ 2 ≤ y ∧ y ≤ 3) ∨ (y=0 ∧ 2 ≤ x ∧ x ≤ 3)

instance (x y : ℕ) : Decidable (facing x y) := by unfold facing; infer_instance

theorem slots (h : facing x y) (a : 0<n) (z : ℤ) : spare x y z n := by
  by_cases b : 2 ≤ n
  · exact spare_long _ _ _ b
  rw [show n=1 by omega]
  rcases h with ⟨rfl,i,j⟩|⟨rfl,i,j⟩
  · exact (spare_one z (x:=y) (by omega)).1
  exact (spare_one z (x:=x) (by omega)).2

theorem includes (n : ℕ) (A : Finset Site) : retained 0 n A ⊆ donors 0 n A := by
  apply union_subset _ subset_union_left
  intro u h
  obtain ⟨p,rfl⟩ := spine_site h
  rw [spine_mem] at h
  exact mem_union_right _ (pad_mem.mpr (by omega))

end
end Detour

end HP3D.Profile.Runs.Strip
