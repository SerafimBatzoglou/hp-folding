module

public import SquareHP.ReadSpans

/-! Convert the free-piece exclusion and minimum choice to a bounded index test. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Strip Strip.Frames Strip.Occupancy
variable {U R : Type} {k : U → R} {x : U → Tape}

namespace Choice
variable (F T C D : Finset ℕ) (S : ℕ → Section) (a : ℤ) (i j : ℕ)

def first (F D : Finset ℕ) (S : ℕ → Section) (a : ℤ) (i j : ℕ) :=
  i ∈ T ∧ i ∉ D ∧ j ∈ Frames.candidates F D S a i ∧
    ∀ l ∈ Finset.range j, l ∉ Frames.candidates F D S a i

instance : Decidable (first T F D S a i j) := by
  unfold first
  infer_instance

theorem assigned : (i ∈ T \ absent F T C D S a ∧ home F D S a i = j) ↔
    first T F D S a i j := by
  let J := Frames.candidates F D S a i
  have mh (h : J.Nonempty) : home F D S a i = J.min' h := dite_eq_left h
  constructor
  · rintro ⟨m,rfl⟩
    obtain ⟨t,n⟩ := Finset.mem_sdiff.mp m
    obtain ⟨b,d,h⟩ := home_hit (Finset.mem_union_left C t) n
    have z : home F D S a i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨b,d⟩,h⟩
    refine ⟨t,fun q => n (Finset.mem_union_left _ q),z,?_⟩
    intro l e c
    have hi := Finset.mem_range.mp e
    rw [mh ⟨_,z⟩] at hi
    exact (not_le_of_gt hi) (Finset.min'_le J l c)
  rintro ⟨t,n,m,h⟩
  obtain ⟨g,u⟩ := Finset.mem_filter.mp m
  obtain ⟨b,d⟩ := Finset.mem_sdiff.mp g
  constructor
  · refine Finset.mem_sdiff.mpr ⟨t,?_⟩
    intro bad
    have free := (Finset.mem_union.mp bad).resolve_left n
    have sep := (Finset.mem_filter.mp free).2
    apply u
    exact Disjoint.mono_right (show (S j).Trim a ⊆ F.biUnion (kept D S a) from
      fun x hx => Finset.mem_biUnion.mpr ⟨j,b,by simpa only [kept,ite_eq_right d] using hx⟩) sep
  have r : J.Nonempty := ⟨j,m⟩
  rw [mh r]
  exact le_antisymm (Finset.min'_le J j m) (le_of_not_gt
    (fun e => h _ (Finset.mem_range.mpr e) (Finset.min'_mem J r)))

theorem load_eq {n : ℕ} (h : T ⊆ Finset.range n) :
    load (T \ absent F T C D S a) (home F D S a) j =
      ∑ i ∈ Finset.range n, if first T F D S a i j then 1 else 0 := by
  rw [Finset.sum_boole,load]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,assigned]
  exact ⟨fun e => ⟨h e.1,e⟩,And.right⟩

end Choice
end SquareHP.Binary.IO
