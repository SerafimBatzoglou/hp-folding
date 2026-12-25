module

public import HP3D.ReturnDonors

/-! Select two nonconsecutive internal H positions with enough room at each end. The number of P beads is unrestricted. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Face
open Grid Lower FccHP

theorem long_enough (a : Gaps) : 2*positives a ≤ Lower.span a := by
  induction a with
  | nil => simp [positives,Lower.span,body]
  | cons k a ih =>
    unfold Lower.span at *
    simp only [positives,body,List.length_cons,List.length_append,List.length_replicate]
    split <;> omega

theorem split_at (a : Gaps) (k : ℕ) (h : k ≤ positives a) :
    ∃ b c, a = b++c ∧ positives b = k := by
  induction a generalizing k with
  | nil => exact ⟨[],[],rfl,(Nat.eq_zero_of_le_zero h).symm⟩
  | cons r a ih =>
    by_cases v : k = 0
    · exact ⟨[],r::a,rfl,v.symm⟩
    let x := if r = 0 then 0 else 1
    change k ≤ x + positives a at h
    obtain ⟨b,c,e,d⟩ := ih (k-x) (by omega)
    refine ⟨r::b,c,by simp [e],?_⟩
    change x + positives b = k
    have : x ≤ 1 := by unfold x; split <;> omega
    omega

theorem at_cut (a b : Gaps) : (core (a++b))[Lower.span a]? = some .H := by
  rw [seam,Lower.span,List.getElem?_append_right le_rfl,Nat.sub_self]
  cases b <;> rfl

theorem choose_two (a : Gaps) (h : 5 ≤ positives a) :
    ∃ i j : ℕ, 4 ≤ i ∧ i+2 ≤ j ∧ j+4 ≤ Lower.span a ∧
      (core a)[i]? = some .H ∧ (core a)[j]? = some .H := by
  obtain ⟨b,c,rfl,u⟩ := split_at a 2 (by omega)
  rw [positives_add] at h
  obtain ⟨d,e,rfl,v⟩ := split_at c 1 (by omega)
  rw [positives_add] at h
  have := long_enough b
  have := long_enough d
  have := long_enough e
  refine ⟨Lower.span b,Lower.span (b++d),by omega,?_,?_,at_cut ..,?_⟩
  · rw [span_append]; omega
  · rw [← List.append_assoc,span_append (b++d)]; omega
  rw [← List.append_assoc]
  exact at_cut ..

def reserved (p q : ℤ) (f : Bool) := Allowed p q (if f then 0 else 2) (if f then 2 else 0)

theorem paid_pair {p q : ℤ} (a : 0 ≤ p ∧ p ≤ 2) (b : 0 ≤ q ∧ q ≤ 2)
    (f triple : Bool) (w : Gaps) (e : 5 ≤ positives w) :
    Lower.Placed w (reserved p q f) (pt 0 p 0) (pt 1 q 0) 23 (selectedSites f) ∧
    ∀ B : Finset Site, donors f triple ⊆ B → Disjoint (selectedSites f) B →
      volume B + 2*(4+2*f.toNat+triple.toNat) ≤ volume (selectedSites f ∪ B) := by
  obtain ⟨i,j,l,d,u,v,t⟩ := choose_two w e
  have r : rise f ≤ 3 := by cases f <;> decide
  have z := visits a b f (Lower.span w) i j (by omega) (by omega) (by omega)
  exact ⟨(z.placed v t).mono (allowed p q f) le_rfl (Finset.Subset.refl _),donor_total f triple⟩

end Face

end HP3D.Profile.Runs.Returns
