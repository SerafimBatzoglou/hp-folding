module

public import HP3D.LongPaths

/-! Restore every covalent H-H edge inside an omitted stretch. Work in bead indices, allowing unbounded polar gaps. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace LocalPath
open Grid Lower FccHP Face

def slots : Gaps → Finset ℕ
  | [] => ∅
  | k::a => (if k=0 then {0} else ∅) ∪ (slots a).image (k+1+·)

theorem slots_count (w : Gaps) : (slots w).card + positives w = w.length := by
  induction w with
  | nil => rfl
  | cons k a ih =>
    have dis : Disjoint (if k=0 then ({0} : Finset ℕ) else ∅)
        ((slots a).image (k+1+·)) := by
      simp [Finset.disjoint_left]
      split <;> simp
    rw [slots,card_union_of_disjoint dis,card_image_of_injective _ (add_right_injective _),
      positives,List.length_cons]
    split <;> simp <;> omega

theorem at_slot {w : Gaps} {i : ℕ} (e : i ∈ slots w) :
    i < Lower.span w ∧ (core w)[i]? = some .H ∧ (core w)[i+1]? = some .H := by
  induction w generalizing i with
  | nil => simp [slots] at e
  | cons k w ih =>
    rw [slots] at e
    rcases mem_union.mp e with h|h
    · split at h
      · rename_i d
        subst k
        rw [mem_singleton] at h
        subst i
        exact ⟨by simp [Lower.span,body],rfl,by cases w <;> rfl⟩
      simp at h
    obtain ⟨j,g,rfl⟩ := mem_image.mp h
    obtain ⟨d,l,r⟩ := ih g
    have u (n : ℕ) : (core (k::w))[k+1+n]? = (core w)[n]? := by
      rw [show k::w = [k]++w by rfl,seam,
        List.getElem?_append_right (by simp [body]),show (body [k]).length=k+1 by simp [body],
        Nat.add_sub_cancel_left]
    rw [u,add_assoc (k+1),u]
    refine ⟨?_,l,r⟩
    rw [show k::w = [k]++w by rfl,span_append,show Lower.span [k]=k+1 by simp [Lower.span,body]]
    omega

def Buffered (w : Gaps) :=
  (core w)[1]? ≠ some .H ∧ (core w)[Lower.span w-1]? ≠ some .H

variable {w : Gaps} {i : ℕ}

theorem buffered {a b : ℕ} {s t : Gaps} (f : w=a::s) (l : w=t++[b])
    (ha : 0 < a) (hb : 0 < b) : Buffered w := by
  have z (j : ℕ) (e : 0 < j) (u : Gaps) : (core (j::u))[1]? ≠ some .H := by
    cases j with
    | zero => omega
    | succ j => simp [core,List.replicate_succ]
  refine ⟨f ▸ z a ha s,?_⟩
  have p : (core w.reverse)[1]? ≠ some .H := by
    rw [l,List.reverse_append,List.reverse_singleton,List.singleton_append]
    exact z _ hb _
  have : 2 ≤ Lower.span w := by
    rw [f]; simp [Lower.span,body]; omega
  rw [core_rev,List.getElem?_reverse (by rw [core_length]; omega),core_length,
    Nat.add_sub_cancel] at p
  exact p

theorem internal (a : Buffered w) (e : i ∈ slots w) : Inside w i ∧ Inside w (i+1) := by
  obtain ⟨d,l,r⟩ := at_slot e
  have : i ≠ 0 := by rintro rfl; exact a.1 r
  have : i ≠ 1 := by rintro rfl; exact a.1 l
  have : i ≠ Lower.span w-1 := by intro h; exact a.2 (h ▸ l)
  have : i+1 ≠ Lower.span w-1 := by intro h; exact a.2 (h ▸ r)
  exact ⟨⟨by omega,by omega,l⟩,by omega,by omega,r⟩

end LocalPath

end HP3D.Profile.Runs.Returns
