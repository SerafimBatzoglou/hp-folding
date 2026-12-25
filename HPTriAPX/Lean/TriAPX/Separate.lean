module
public import TriAPX.Splice

/-! A lattice enclosure has no component without a boundary point.
Two disjoint backbone intervals far enough from both ends cannot
enclose one another. This also excludes shared enclosed sites. -/
@[expose] public section
namespace TriAPX
open Finset

namespace Circuit
variable (C D : Circuit)

theorem disjoint_of_access (left : Disjoint C.rim D.disk)
    (right : Disjoint D.rim C.disk) : Disjoint C.disk D.disk := by
  have h : Sealed ∅ (C.disk ∩ D.disk) := by
    intro z hz _ t step
    obtain ⟨a,b⟩ := mem_inter.mp hz
    exact mem_inter.mpr
      ⟨C.sealed _ a (fun r => disjoint_left.mp left r b) _ step,
       D.sealed _ b (fun r => disjoint_left.mp right r a) _ step⟩
  apply disjoint_left.mpr
  intro z a b
  obtain ⟨t,_,bad,_⟩ := h.peak ⟨z,mem_inter.mpr ⟨a,b⟩⟩ (1,0) (1,0) (by decide) (by decide)
  exact notMem_empty _ bad

theorem disk_box {c : Site} {s : ℕ} (sub : C.rim ⊆ square c s) :
    C.disk ⊆ square c s := by
  let B : Hex := ⟨c.1-s,c.1+s,c.2-s,c.2+s,c.1-c.2-2*s,c.1-c.2+2*s⟩
  have a : C.rim ⊆ B.sites := by
    intro z h
    have hz := sub h
    simp only [Hex.mem,axialBox,B,square,mem_product,mem_Icc] at hz ⊢
    omega
  exact fun _ hz => (mem_filter.mp ((C.mem_disk.mp hz).in_hex a)).1

end Circuit

namespace Fold
variable {w : Word} (f : Fold w) {C : Circuit}

theorem along_disk {a b : Idx w} (ha : f.pos a ∈ C.disk)
    (off : ∀ i : Idx w, (a.val ≤ i.val ∧ i.val ≤ b.val) ∨
      (b.val ≤ i.val ∧ i.val ≤ a.val) → f.pos i ∉ C.rim) :
    f.pos b ∈ C.disk := by
  by_cases eq : a.val = b.val
  · rwa [←Fin.ext eq]
  have step {j : Idx w} (h : (a.val ≤ j.val ∧ j.val ≤ b.val) ∨
      (b.val ≤ j.val ∧ j.val ≤ a.val)) (hj : f.pos j ∈ C.disk) (e : Adj (f.pos j) (f.pos b)) :
      f.pos b ∈ C.disk := C.sealed _ hj (off j h) _ e
  by_cases le : a.val < b.val
  · have e : (prev b).val + 1 = b.val := by simp [prev]; omega
    apply step (j := prev b) (by omega) _ (f.step _ _ e)
    exact along_disk ha (fun i h => off i (by omega))
  have e : b.val+1 = (nextIdx b).val := by simp [nextIdx]; omega
  apply step (j := nextIdx b) (by omega) _ (f.step _ _ e).symm
  exact along_disk ha (fun i h => off i (by omega))
termination_by b.val-a.val + (a.val-b.val)
decreasing_by all_goals omega

variable {l r : Idx w} {s : ℕ}

theorem bounded_disk (tail : Tailed w s) (hl : l ∈ hs w) (hr : r ∈ hs w)
    (part : C.rim ⊆ (Icc l r).image f.pos) :
    C.disk.card ≤ (2*s+1)^2 := by
  rw [←square_size (f.pos l)]
  apply card_le_card
  apply C.disk_box
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (part hz)
  have t := f.range_box (mem_Icc.mp hi).1
  have w := tail.width l hl r hr
  simp only [square,mem_product,mem_Icc,Fin.le_def] at t hi ⊢
  omega

theorem outer_access (tail : Tailed w s) (hl : l ∈ hs w) (hr : r ∈ hs w)
    (part : C.rim ⊆ (Icc l r).image f.pos) {j : Idx w} (outside : j < l ∨ r < j) :
    f.pos j ∉ C.disk := by
  intro hj
  have bound := f.bounded_disk tail hl hr part
  have no (i : Idx w) (h : i < l ∨ r < i) : f.pos i ∉ C.rim := by
    intro t
    obtain ⟨u,m,eq⟩ := mem_image.mp (part t)
    obtain rfl := f.avoid eq
    rw [mem_Icc] at m
    exact h.elim m.1.not_gt m.2.not_gt
  rcases outside with left|right
  · have sub : (Iio l).image f.pos ⊆ C.disk := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      rw [mem_Iio,Fin.lt_def] at hi
      rw [Fin.lt_def] at left
      exact f.along_disk hj (fun k h => no k (.inl (Fin.lt_def.mpr (by omega))))
    have := (card_le_card sub).trans bound
    rw [card_image_of_injective _ f.avoid,Fin.card_Iio] at this
    exact (tail.left l hl).not_ge this
  have sub : (Ioi r).image f.pos ⊆ C.disk := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [mem_Ioi,Fin.lt_def] at hi
    rw [Fin.lt_def] at right
    exact f.along_disk hj (fun k h => no k (.inr (Fin.lt_def.mpr (by omega))))
  have := (card_le_card sub).trans bound
  rw [card_image_of_injective _ f.avoid,Fin.card_Ioi] at this
  exact (tail.right r hr).not_ge this

end Fold
end TriAPX
