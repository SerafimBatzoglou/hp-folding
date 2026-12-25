module

public import HP3D.Loans

/-! A lower bound obtained by adding the internal edges of a layer
and its crossings to the first layer of a suffix. -/
@[expose] public section
namespace HP3D.Lower
open Grid FccHP Finset

def planar (s : Finset Site) (z : ℤ) := ∀ p ∈ s, height p = 2*z

theorem bar_planar (x y z : ℤ) (n : ℕ) : planar (bar x y z n) z := by
  intro p e
  obtain ⟨i,_,rfl⟩ := mem_image.mp e
  rw [site_height,pz]

theorem bar_shift (x y z a b c : ℤ) (n : ℕ) :
    shift (site (pt a b c)) (bar x y z n) = bar (x+a) (y+b) (z+c) n := by
  rw [shift,bar,bar,image_image]
  apply image_congr
  intro i _
  rw [Function.comp_apply,← site_add]
  apply congrArg site
  apply extCell <;> simp <;> omega

theorem placed_height {a : Gaps} {x y : Cell} {B : Finset Site}
    (h : Placed a (slab x y) x y (5*a.length) B) :
    ∀ p ∈ B, 2*x 2 ≤ height p ∧ height p ≤ 2*y 2 := by
  obtain ⟨v,e,_,_,m⟩ := h
  intro p hp
  obtain ⟨i,l,_,rfl⟩ := m p hp
  rw [site_height]
  have := (e.inside _ l).1
  have := (e.inside _ l).2.1
  omega

theorem push {a b : Gaps} {x y u v : Cell} {S T A : Finset Site}
    (p : Stack a x y S) (q : Stack b u v T) (e : Joinable y u) (n : ℕ)
    (first : A ⊆ T) :
    Stack (a ++ [n] ++ b) x v (S ∪ T) ∧
    volume S + volume T + 2*links S A ≤ volume (S ∪ T) := by
  have d : Disjoint S T := by
    apply disjoint_left.mpr
    intro w s t
    have := (placed_height p.placed w s).2
    have := (placed_height q.placed w t).1
    have := e.1
    omega
  refine ⟨p.append q e n,?_⟩
  rw [volume_union d]
  have := links_mono (Subset.refl S) first
  omega

def six (z : ℤ) := bar 0 0 z 2 ∪ bar 0 1 z 2

theorem six_shift (z k : ℤ) : shift (site (pt 0 0 k)) (six z) = six (z+k) := by
  unfold six
  rw [shift,image_union]
  rw [← shift,← shift,bar_shift,bar_shift,add_zero,add_zero]

theorem six_volume (z : ℤ) : volume (six z) = 18 := by
  have e := volume_shift (site (pt 0 0 z)) (six 0)
  rw [six_shift,zero_add] at e
  exact e.trans (by decide +kernel)

theorem six_cross (z : ℤ) : links (six z) (six (z+1)) = 13 := by
  have e := links_shift (site (pt 0 0 z)) (six 0) (six 1)
  rw [six_shift,six_shift,zero_add,add_comm (1:ℤ)] at e
  exact e.trans (by decide +kernel)

theorem six_stack {a : Gaps} (l : a.length = 5) (y z : ℤ) (h : y = 0 ∨ y = 1) :
    Stack a (pt 0 y z) (pt 0 (1-y) z) (six z) := by
  obtain ⟨c,d,e,f,g,rfl⟩ : ∃ c d e f g, a = [c,d,e,f,g] := by
    exact ⟨a[0],a[1],a[2],a[3],a[4],by
      apply List.ext_getElem (by simpa using l)
      intro i hi _
      have : i < 5 := by omega
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega)
        with rfl|rfl|rfl|rfl|rfl <;> rfl⟩
  have q := deck (short_row [c,d] le_rfl) (short_row [f,g] le_rfl) 0 y 0 (1-y) z e
    (by unfold aligns; rcases h with rfl|rfl <;> simp)
  rcases h with rfl|rfl
  · exact q
  rw [six,union_comm]
  exact q

theorem pile (n : ℕ) (a : Gaps) (l : a.length = 6*n+5) (y z : ℤ) (h : y = 0 ∨ y = 1) :
    ∃ v B, Stack a (pt 0 y z) v B ∧ six z ⊆ B ∧ 44*n+18 ≤ volume B := by
  induction n generalizing a y z with
  | zero =>
    exact ⟨_,six z,six_stack (by omega) y z h,Subset.refl _,by rw [six_volume]⟩
  | succ n ih =>
    have len : (a.take 5).length = 5 := by rw [List.length_take]; omega
    have t := six_stack len y z h
    obtain ⟨v,B,g,k,c⟩ := ih (a.drop 6) (by rw [List.length_drop]; omega)
      (1-y) (z+1) (by omega)
    have idx : 5 < a.length := by omega
    have j : Joinable (pt 0 (1-y) z) (pt 0 (1-y) (z+1)) := ⟨rfl,rfl,.inl rfl⟩
    obtain ⟨s,p⟩ := push t g j a[5] k
    rw [← List.take_succ_eq_append_getElem idx,List.take_append_drop] at s
    rw [six_volume,six_cross] at p
    exact ⟨v,_,s,subset_union_left,by omega⟩

theorem block_score (n : ℕ) (a : Gaps) (h : a.length = 6*n+6) :
    16*n+3+positives a ≤ value 4 a := by
  have l : 6*n+5 < a.length := by omega
  have k : (a.take (6*n+5)).length = 6*n+5 := by rw [List.length_take]; omega
  obtain ⟨v,B,s,_,p⟩ := pile n _ k 0 0 (.inl rfl)
  have t := s.earns a[6*n+5]
  rw [← List.take_succ_eq_append_getElem l,show 6*n+5+1 = a.length by omega,List.take_length] at t
  unfold credit gain price at t
  omega

theorem pos_le (a : Gaps) : positives a ≤ a.length := by
  induction a with
  | nil => simp [positives]
  | cons k a ih => simp only [positives,List.length_cons]; split <;> omega

theorem all_score (a : Gaps) : 8*a.length + 3*positives a ≤ 3*value 4 a + 94 := by
  by_cases h : a.length < 6
  · have := pos_le a; omega
  let n := a.length / 6 - 1
  let m := 6*n+6
  have b : m ≤ a.length ∧ a.length ≤ m+5 := by unfold m n; omega
  have l : (a.take m).length = 6*n+6 := by rw [List.length_take,min_eq_left b.1]
  have t := block_score n _ l
  have j := value_add 4 (a.take m) (a.drop m)
  have p := positives_add (a.take m) (a.drop m)
  rw [List.take_append_drop] at j p
  have q := pos_le (a.drop m)
  rw [List.length_drop] at q
  unfold m at *
  omega

theorem dense_gain (a : Gaps) (h : 5*positives a ≥ 4*a.length)
    (l : 2500 ≤ a.length) : (a.length : ℤ) ≤ 10*gain 4 a := by
  have := all_score a
  unfold gain price
  omega

end HP3D.Lower
