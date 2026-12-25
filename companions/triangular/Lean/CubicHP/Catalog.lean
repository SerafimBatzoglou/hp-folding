module

public import CubicHP.Census

/-! Absolute middle indices of the black-starting strands. The catalog
    retains occurrences even for equal gate lists and equal names. -/
@[expose] public section
namespace CubicHP.Spell
variable {k b g m : ℕ} {ss : List Strand} {s : Strand}

def block (k : ℕ) (s : Strand) :=
  if s.white then ∅ else (levels s.gates k).image fun i => span (s.gates.take i) + 2

theorem mem_block : b ∈ block k s ↔ s.white = false ∧
    ∃ l r, s.gates = l++r ∧ b = span l+2 ∧ span l % 2 = k := by
  unfold block
  cases c : s.white with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,true_and,Finset.mem_image,mem_levels]
    constructor
    · rintro ⟨i,⟨_,p⟩,rfl⟩
      exact ⟨_,_,(List.take_append_drop i s.gates).symm,rfl,p⟩
    · rintro ⟨l,r,e,rfl,p⟩
      have eq : s.gates.take l.length = l := by
        rw [e,List.take_append_of_le_length le_rfl,List.take_length]
      exact ⟨l.length,⟨by rw [e,List.length_append]; omega,by rwa [eq]⟩,by rw [eq]⟩

theorem block_count (k : ℕ) (s : Strand) : (block k s).card = count k s := by
  unfold block count
  split
  · rfl
  · apply Finset.card_image_of_injOn
    intro i hi j hj eq
    have li := (mem_levels.mp hi).1
    have lj := (mem_levels.mp hj).1
    have p := (List.take_append_drop i s.gates).trans (List.take_append_drop j s.gates).symm
    have h := congrArg List.length (span_inj p (Nat.add_right_cancel eq)).1
    rwa [List.length_take_of_le li,List.length_take_of_le lj] at h

def skipStrand (g m : ℕ) (s : Strand) (ss : List Strand) :=
  span s.gates + 2 + steps g m s (ss.headD s)

def catalog (g m k : ℕ) : List Strand → Finset ℕ
  | [] => ∅
  | s::ss => block k s ∪ (catalog g m k ss).image (skipStrand g m s ss + ·)

theorem catalog_count (g m k : ℕ) (ss : List Strand) :
    (catalog g m k ss).card = (ss.map (count k)).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have dis : Disjoint (block k s) ((catalog g m k ss).image (skipStrand g m s ss + ·)) := by
      rw [Finset.disjoint_left]
      intro i hi u
      obtain ⟨_,l,r,e,b,_⟩ := mem_block.mp hi
      obtain ⟨j,_,eq⟩ := Finset.mem_image.mp u
      unfold skipStrand at eq
      rw [e,span_append] at eq
      have pos : 4 ≤ steps g m s (ss.headD s) := by unfold steps; omega
      omega
    rw [catalog,Finset.card_union_of_disjoint dis,block_count,
      Finset.card_image_of_injective _ (add_right_injective _),ih,List.map_cons,List.sum_cons]

theorem offset_step (g m : ℕ) (s t : Strand) (pre post : List Strand) :
    offset g m (s::pre) t =
    skipStrand g m s (pre ++ t::post) + offset g m pre t := by
  rw [offset,skipStrand]
  cases pre <;> simp

theorem mem_catalog : b ∈ catalog g m k ss ↔
    ∃ pre s post l r, Address g m ss b pre s post l r ∧ s.white = false ∧ span l % 2 = k := by
  induction ss generalizing b with
  | nil =>
    rw [catalog]
    constructor
    · simp
    · rintro ⟨_,_,_,_,_,a,_⟩
      have := a.strand
      simp at this
  | cons s ss ih =>
    rw [catalog,Finset.mem_union,mem_block,Finset.mem_image]
    constructor
    · rintro (⟨col,l,r,e,eq,p⟩|⟨j,u,rfl⟩)
      · exact ⟨[],s,ss,l,r,⟨rfl,e,by simpa [offset]⟩,col,p⟩
      · obtain ⟨pre,t,post,l,r,a,col,p⟩ := ih.mp u
        refine ⟨s::pre,t,post,l,r,⟨by rw [List.cons_append,← a.strand],a.gates,?_⟩,col,p⟩
        rw [offset_step g m s t pre post,← a.strand,a.index]
        omega
    · rintro ⟨pre,t,post,l,r,a,col,p⟩
      have e := a.strand
      have eq := a.index
      cases pre with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        exact .inl ⟨col,l,r,a.gates,by simpa [offset] using eq,p⟩
      | cons u pre =>
        obtain ⟨rfl,d⟩ := List.cons.inj e
        refine .inr ⟨offset g m pre t + span l + 2,ih.mpr
          ⟨pre,t,post,l,r,⟨d,a.gates,rfl⟩,col,p⟩,?_⟩
        change ss = pre ++ t::post at d
        rw [offset_step g m s t pre post,← d] at eq
        omega

end CubicHP.Spell
