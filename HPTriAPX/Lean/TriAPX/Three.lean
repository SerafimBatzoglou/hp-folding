module
public import TriAPX.Attachment

/-! Disjoint large disks attached near one lattice point. There
can be at most three, and in a triple the phases must alternate. -/
@[expose] public section
namespace TriAPX
open Finset

variable {ι : Type} {b : ℤ} {p : Site}

/-- With at least three centers each must aim at one corner direction. -/
theorem Arm.family {S : Finset ι} (f : ι → Arm b)
    (far : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i).Far (f j)) (many : 3 ≤ S.card) :
    ∃ d : ι → Ray, (∀ i ∈ S, (f i).Aims (d i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d i ≠ d j ∧ ¬NextRay (d i) (d j) := by
  classical
  have each (i : ι) : ∃ u : Ray, i ∈ S → (f i).Aims u := by
    by_cases hi : i ∈ S
    · have a := card_erase_add_one hi
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (S.erase i).card by omega)
      have c := card_erase_add_one hj
      obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((S.erase i).erase j).card by omega)
      obtain ⟨ji,y⟩ := mem_erase.mp hj
      obtain ⟨kj,z⟩ := mem_erase.mp hk
      obtain ⟨ki,w⟩ := mem_erase.mp z
      obtain ⟨u,t⟩ := Arm.aim (far i hi j y ji.symm) (far i hi k w ki.symm)
        (far j y k w kj.symm)
      exact ⟨u,fun _ => t⟩
    exact ⟨0,fun t => (hi t).elim⟩
  choose d h using each
  exact ⟨d,h,fun i hi j hj ne => (h i hi).separated (h j hj) (far i hi j hj ne)⟩

theorem ray_limit {S : Finset ι} (d : ι → Ray)
    (apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d i ≠ d j ∧ ¬NextRay (d i) (d j)) :
    S.card ≤ 3 := by
  have t : ∀ i j : Ray, i.val / 2 = j.val / 2 → i = j ∨ NextRay i j := by decide +kernel
  rw [←card_range 3]
  refine card_le_card_of_injOn (fun i => (d i).val / 2) ?_ ?_
  · intro i _
    exact mem_range.mpr (show (d i).val / 2 < 3 by omega)
  intro i hi j hj eq
  by_contra ne
  obtain ⟨different,far⟩ := apart i hi j hj ne
  exact far ((t _ _ eq).resolve_left different)

/-- b may be D plus 10000 times the largest d. Pairwise disjointness
is needed only on the open lattice sites, allowing common boundary sites. -/
theorem Attached.three {S : Finset ι} (f : ι → Attached p b)
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (f i).C.openSites (f j).C.openSites) :
    S.card ≤ 3 ∧ (S.card = 3 →
      ∃ d : ι → Ray,
        (∀ i ∈ S, gauge ((f i).C.center (f i).R - p - rayPoint (d i) (f i).R) ≤ 8*b) ∧
        ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d i ≠ d j ∧ ¬NextRay (d i) (d j)) := by
  by_cases few : S.card < 3
  · exact ⟨few.le,fun e => (few.ne e).elim⟩
  obtain ⟨d,hit,ne⟩ := Arm.family (S := S) (fun i => (f i).arm)
    (fun i hi j hj t => (f i).far _ (dis i hi j hj t)) (by omega)
  exact ⟨ray_limit d ne,fun _ => ⟨d,hit,ne⟩⟩

end TriAPX
