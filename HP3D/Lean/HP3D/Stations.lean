module

public import HP3D.SheetLanes

/-! A local interface for placement. Assign an exterior region to
each gap. Only the adjacent stations are shared between pieces. -/
@[expose] public section
namespace HP3D.Lower
open FccHP Grid Finset

abbrev Space := ℕ → Set Cell

def region (v : Track) (s : Space) (n : ℕ) : Set Cell :=
  {p | (∃ i ≤ n, v i = p) ∨ ∃ i < n, p ∈ s i}

def stations (v : Track) (n : ℕ) := (range (n+1)).image (site ∘ v)

theorem station_mem {u : Site} {v : Track} {n : ℕ} :
    u ∈ stations v n ↔ ∃ i ≤ n, site (v i) = u := by
  simp only [stations,mem_image,Function.comp_apply,mem_range,Nat.lt_succ_iff]

def edgeZone (p q : Cell) (s : Set Cell) := insert p (insert q s)

structure Layout (v : Track) (s : Space) (a : Gaps) : Prop where
  simple : Simple v a.length
  edges : ∀ i (h : i < a.length), Placed [a[i]]
    (edgeZone (v i) (v (i+1)) (s i)) (v i) (v (i+1)) 5 {site (v i), site (v (i+1))}
  clear : ∀ i < a.length, ∀ j ≤ a.length, v j ∉ s i
  apart : ∀ i < a.length, ∀ j < a.length, i < j → ∀ p ∈ s i, p ∉ s j

variable {v : Track} {s : Space} {a : Gaps} {k : ℕ}

theorem Layout.tail (h : Layout v s (k::a)) :
    Layout (fun i => v (i+1)) (fun i => s (i+1)) a := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi j hj e
    exact Nat.succ.inj (h.simple _ (by simpa) _ (by simpa) e)
  · intro i hi
    have e := h.edges (i+1) (by simpa)
    rw [List.getElem_cons_succ] at e
    exact e
  · intro i hi j hj
    exact h.clear _ (by simpa) _ (by simpa)
  intro i hi j hj ij
  exact h.apart _ (by simpa) _ (by simpa) (by simpa)

theorem Layout.assemble (h : Layout v s a) :
    Placed a (region v s a.length) (v 0) (v a.length) (5*a.length) (stations v a.length) := by
  induction a generalizing v s with
  | nil =>
    have h0 : v 0 ∈ region v s 0 := by exact .inl ⟨0,le_rfl,rfl⟩
    have u : Wire (region v s 0) (v 0) (v 0) (span []) (5*0) := by
      refine ⟨_,Trace.zero h0,?_,steps_any _ _⟩
      intro i hi j hj _
      have : span [] = 0 := rfl
      omega
    apply (endpoints [] u).mono (Set.Subset.refl _) le_rfl
    intro z hz
    obtain ⟨i,hi,rfl⟩ := station_mem.mp hz
    have : i = 0 := by simpa using hi
    simp [this]
  | cons k a ih =>
    let w := fun i => v (i+1)
    let r := fun i => s (i+1)
    have g := ih h.tail
    have b := h.edges 0 (by simp)
    have joint : ∀ p ∈ edgeZone (v 0) (v 1) (s 0), p ∈ region w r a.length → p = v 1 := by
      rintro p (e|e|u) h'
      · subst p
        rcases h' with ⟨i,l,eq⟩|⟨i,l,m⟩
        · have := h.simple (i+1) (by simpa) 0 (by simp) eq
          omega
        exact False.elim (h.clear (i+1) (by simpa) 0 (by simp) m)
      · exact e
      rcases h' with ⟨i,l,rfl⟩|⟨i,l,m⟩
      · exact False.elim (h.clear 0 (by simp) (i+1) (by simpa) u)
      exact False.elim (h.apart 0 (by simp) (i+1) (by simpa) (by omega) _ u m)
    apply (b.append g joint).mono
    · rintro p ((e|e|u)|⟨i,l,e⟩|⟨i,l,m⟩)
      · exact .inl ⟨0,Nat.zero_le _,e.symm⟩
      · exact .inl ⟨1,by simp,e.symm⟩
      · exact .inr ⟨0,by simp,u⟩
      · exact .inl ⟨i+1,by simpa,e⟩
      exact .inr ⟨i+1,by simpa,m⟩
    · simp [Nat.mul_add,Nat.add_comm]
    intro z hz
    obtain ⟨i,hi,rfl⟩ := station_mem.mp hz
    cases i with
    | zero => exact mem_union_left _ (mem_insert_self ..)
    | succ i => exact mem_union_right _ (station_mem.mpr ⟨i,by simpa using hi,rfl⟩)

theorem Layout.earns (h : Layout v s a) (r : ℕ)
    (bounds : ∀ p ∈ region v s a.length, v 0 2 ≤ p 2 ∧ p 2 ≤ v a.length 2) :
    credit (a ++ [r]) (stations v a.length) ≤ 10*gain 4 (a ++ [r]) + 176280 := by
  apply h.assemble.earns 4 r bounds
  simp only [budget,List.length_append,List.length_cons,List.length_nil]
  omega

end HP3D.Lower
