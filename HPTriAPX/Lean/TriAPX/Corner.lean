module
public import TriAPX.Extrema

/-! If the fourth point of a unit rhombus were missing, all three
occupied corners would be forced to use it as a covalent P neighbor. -/
@[expose] public section
namespace TriAPX
open Finset

set_option maxHeartbeats 4000000 in
theorem corner_table : ∀ D ∈ dirs.powerset, 2 ≤ D.card → D.card < 4 →
    D.card + (supports D).card = 4 →
    ∀ a ∈ dirs, ∀ b ∈ dirs, a+b ∈ dirs →
    (a ∈ D → b ∈ D → a+b ∈ D) ∧
    (-a ∈ D → b ∉ D → ∃ u ∈ supports D, proj u a ≤ proj u b) := by
  decide +kernel

variable {X : Finset Site} {x a b : Site}

/-- Closure of the two-step, sixty-degree turn under interchanging the steps. -/
def Diamond (X : Finset Site) : Prop :=
  ∀ x ∈ X, ∀ a ∈ dirs, ∀ b ∈ dirs, a+b ∈ dirs →
    x+a ∈ X → x+b ∈ X → x+(a+b) ∈ X

theorem Sharp.tip (s : Sharp X) (hx : x ∈ X) (ha : a ∈ dirs) (hb : b ∈ dirs)
    (hd : a+b ∈ dirs) (pa : x+a ∈ X) (pb : x+b ∈ X) (hole : x+(a+b) ∉ X) :
    (link X (x+a)).card = 4 := by
  by_contra ne
  have d := s.sparse _ pa
  have t := (corner_table (link X (x+a)) (mem_powerset.mpr (link_sub ..))
    (s.min_degree pa) (by omega) (s.local_eq pa) a ha b hb hd).2
  have neg : -a ∈ dirs := by
    have h : Adj x (x+a) := by simpa only [Adj,add_sub_cancel_left] using ha
    simpa only [Adj,sub_add_cancel_left] using h.symm
  have aa : -a ∈ link X (x+a) := mem_link.mpr ⟨neg,by simpa only [add_neg_cancel_right] using hx⟩
  have bn : b ∉ link X (x+a) := by
    intro e
    exact hole (by simpa only [add_assoc] using (mem_link.mp e).2)
  obtain ⟨u,hu,le⟩ := t aa bn
  have distinct : x+a ≠ x+b := by
    intro e
    have := add_left_cancel e
    have impossible : ∀ v ∈ dirs, v+v ∉ dirs := by decide +kernel
    exact impossible a ha (by rwa [← this] at hd)
  have h := s.strict pa pb distinct hu
  rw [proj_add,proj_add] at h
  omega

theorem Sharp.base (s : Sharp X) (hx : x ∈ X) (ha : a ∈ dirs) (hb : b ∈ dirs)
    (hd : a+b ∈ dirs) (pa : x+a ∈ X) (pb : x+b ∈ X) (hole : x+(a+b) ∉ X) :
    (link X x).card = 4 := by
  by_contra ne
  have d := s.sparse _ hx
  have t := (corner_table (link X x) (mem_powerset.mpr (link_sub ..))
    (s.min_degree hx) (by omega) (s.local_eq hx) a ha b hb hd).1
  exact hole (mem_link.mp (t (mem_link.mpr ⟨ha,pa⟩) (mem_link.mpr ⟨hb,pb⟩))).2

end TriAPX
