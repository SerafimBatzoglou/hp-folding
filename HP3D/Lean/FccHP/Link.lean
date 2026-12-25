module

public import FccHP.Model

/-! Local FCC geometry. Only the link at the origin is enumerated. -/
@[expose] public section
namespace FccHP

variable {x y z : Site}

theorem adj_irrefl (x : Site) : ¬ Adj x x := by
  simp only [Adj, sub_self]
  decide

abbrev Touch (y z : Site) := z = y ∨ Adj y z

theorem adj_sub (x y z : Site) : Adj (y-x) (z-x) ↔ Adj y z := by
  simp only [Adj, sub_sub_sub_cancel_right]

theorem touch_sub (x y z : Site) : Touch (y-x) (z-x) ↔ Touch y z := by
  simp only [Touch, sub_left_inj, adj_sub]

def common (x y : Site) := (star x).filter (Adj y)

theorem common_comm (x y : Site) : common x y = common y x := by
  ext z
  simp only [common, Finset.mem_filter, mem_star, and_comm]

def shared (x y z : Site) :=
  (star x).filter fun t => Touch y t ∧ Touch z t

theorem card_map (x : Site) (p : Site → Prop) [DecidablePred p] :
    ((star x).filter p).card = (dirs.filter fun d => p (x+d)).card := by
  rw [← Finset.card_image_of_injective (dirs.filter fun d => p (x+d)) (add_right_injective x)]
  apply congrArg Finset.card
  ext t
  simp only [star, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨d,h,rfl⟩,q⟩
    exact ⟨d,⟨h,q⟩,rfl⟩
  · rintro ⟨d,⟨h,q⟩,rfl⟩
    exact ⟨⟨d,h,rfl⟩,q⟩

set_option maxHeartbeats 3000000 in
theorem four_common (a : Adj x y) : (common x y).card = 4 := by
  have origin : ∀ u ∈ dirs, (dirs.filter (Adj u)).card = 4 := by decide +kernel
  rw [common, card_map]
  convert origin (y-x) a using 2
  ext d
  simp only [Finset.mem_filter]
  rw [← adj_sub x y (x+d), add_sub_cancel_left]

set_option maxHeartbeats 6000000 in
theorem shared_bound (a : Adj x y) (b : Adj x z) (ne : y ≠ z) :
    (shared x y z).card ≤ 3 ∧ ((shared x y z).card = 3 → Adj y z) := by
  have origin : ∀ u ∈ dirs, ∀ v ∈ dirs, u ≠ v →
      (dirs.filter fun d => Touch u d ∧ Touch v d).card ≤ 3 ∧
      ((dirs.filter fun d => Touch u d ∧ Touch v d).card = 3 → Adj u v) := by
    decide +kernel
  have eq : (shared x y z).card =
      (dirs.filter fun d => Touch (y-x) d ∧ Touch (z-x) d).card := by
    rw [shared, card_map]
    apply congrArg Finset.card
    ext d
    simp only [Finset.mem_filter]
    rw [← touch_sub x y (x+d), ← touch_sub x z (x+d), add_sub_cancel_left]
  rw [eq, ← adj_sub x y z]
  exact origin _ a _ b (fun h => ne (sub_left_inj.mp h))

end FccHP
