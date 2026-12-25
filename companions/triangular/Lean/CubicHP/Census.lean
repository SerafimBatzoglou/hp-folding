module

public import CubicHP.Returns

/-! Count triple levels by prefix parity. Each list of d gates has
    d+1 levels, including both boundary triples. -/
@[expose] public section
namespace CubicHP.Spell
variable {k i B g m w M : ℕ} {ds l r : List ℕ}

def levels (ds : List ℕ) (k : ℕ) :=
  (Finset.range (ds.length+1)).filter fun i => span (ds.take i) % 2 = k

theorem mem_levels : i ∈ levels ds k ↔ i ≤ ds.length ∧ span (ds.take i) % 2 = k := by
  simp [levels,Nat.lt_succ_iff]

theorem level_total (ds : List ℕ) :
    (levels ds 0).card + (levels ds 1).card = ds.length+1 := by
  have e : levels ds 1 =
      (Finset.range (ds.length+1)).filter fun i => ¬ span (ds.take i) % 2 = 0 := by
    ext i
    simp only [levels,Finset.mem_filter]
    apply and_congr_right
    intro _
    omega
  rw [e,levels,Finset.card_filter_add_card_filter_not,Finset.card_range]

theorem pass_count (p : Plain l) : (levels (passes l) 1).card = l.length+1 := by
  have e : levels (passes l) 1 =
      (Finset.range (l.length+1)).image (l.length+1+·) := by
    ext i
    rw [mem_levels,passes_length,pass_parity p,Finset.mem_image]
    constructor
    · intro a
      exact ⟨i-(l.length+1),Finset.mem_range.mpr (by omega),by omega⟩
    · rintro ⟨j,h,rfl⟩
      rw [Finset.mem_range] at h
      omega
  rw [e,Finset.card_image_of_injective _ (add_right_injective _),Finset.card_range]

/-- The intervening two starts the next block at a new level. -/
theorem levels_add (l r : List ℕ) (e : span l % 2 = 0) (k : ℕ) :
    (levels (l++2::r) k).card = (levels l k).card + (levels r k).card := by
  have eq : levels (l++2::r) k = levels l k ∪ (levels r k).image (l.length+1+·) := by
    ext i
    simp only [mem_levels,List.length_append,List.length_cons,Finset.mem_union,Finset.mem_image]
    by_cases low : i ≤ l.length
    · rw [List.take_append_of_le_length low]
      constructor
      · exact fun h => .inl ⟨low,h.2⟩
      · rintro (h|⟨j,_,d⟩)
        · exact ⟨by omega,h.2⟩
        · omega
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show l.length+1 ≤ i by omega)
      rw [take_past (by omega),show l.length+1+j-l.length = j+1 by omega,
        List.take_succ_cons,span_append,show span (2::r.take j) = 16 + span (r.take j) by rfl]
      constructor
      · intro a
        exact .inr ⟨j,⟨by omega,by omega⟩,rfl⟩
      · rintro (h|⟨x,⟨hx,v⟩,d⟩)
        · omega
        · have := Nat.add_left_cancel d
          subst x
          omega
  have dis : Disjoint (levels l k) ((levels r k).image (l.length+1+·)) := by
    rw [Finset.disjoint_left]
    intro i hi u
    have a := (mem_levels.mp hi).1
    obtain ⟨j,_,e'⟩ := Finset.mem_image.mp u
    omega
  rw [eq,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (add_right_injective _)]

theorem supply_ratio (p : Intervals B ds) :
    3*(levels ds 1).card = ds.length+1 := by
  induction p with
  | last h _ => rw [pass_count h,passes_length]; omega
  | more h _ _ ih =>
    rw [levels_add _ _ h.triple_even,pass_count h,List.length_append,List.length_cons,passes_length]
    omega

def count (k : ℕ) (s : Strand) := if s.white then 0 else (levels s.gates k).card

theorem supply_count (x z : Name M w) (pos : 0 < w) :
    count 0 (supply x z) = 2*(K w*M+1) ∧ count 1 (supply x z) = K w*M+1 := by
  have e := supply_ratio (supply_intervals x z pos)
  have a := level_total (supply x z).gates
  have t := supply_length x z
  change (levels (supply x z).gates 0).card = _ ∧ (levels (supply x z).gates 1).card = _
  omega

theorem data_count (s : Side) (x z : Name M w) :
    count 0 (data s x z) = K w*M+1 ∧ count 1 (data s x z) = 0 := by
  have a := level_total (data s x z).gates
  rw [data_length] at a
  have e : levels (data s x z).gates 1 = ∅ := by
    ext i
    have t := even_span ((data s x z).gates.take i)
      (fun q h => data_even _ _ _ q (List.mem_of_mem_take h))
    simp [mem_levels,t]
  rw [e,Finset.card_empty,Nat.add_zero] at a
  exact ⟨a,show (levels _ 1).card = 0 by rw [e,Finset.card_empty]⟩

end CubicHP.Spell
