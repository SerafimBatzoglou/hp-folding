module

public import SquareHP.Global

/-! Work on individual physical row labels. The number of full sites
    missing in two different B rows is bounded by the total deficit. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open scoped Classical
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
  {i j : HPos B.schedule.tape.word} {r t : ℕ}

theorem row_exists (hr : r ≤ 20) : ∃ a : Fin 21, row a.val = r := by
  by_cases h : r%2 = 0
  · refine ⟨⟨r/2,by omega⟩,?_⟩
    change row (r/2) = r
    unfold row
    split <;> omega
  · refine ⟨⟨(41-r)/2,by omega⟩,?_⟩
    change row ((41-r)/2) = r
    unfold row
    split <;> omega

noncomputable def pool (r : ℕ) :=
  Finset.univ.filter fun i : HPos B.schedule.tape.word => B.lineNo i = r

@[simp] theorem mem_pool : i ∈ B.pool r ↔ B.lineNo i = r := by simp [pool]

theorem pool_size (hr : r ≤ 20) : (B.pool r).card = s.width r := by
  obtain ⟨a,rfl⟩ := row_exists hr
  let g := fun j : Fin (s.width (row a.val)) => (Mark.mk a j : Mark s).site B.schedule.tape
  have inj : Function.Injective g := by
    intro x y eq
    have h : (Mark.mk a x : Mark s) = Mark.mk a y := (Mark.site_bijective B.schedule.tape).1 eq
    cases h
    rfl
  have trans : B.pool (row a.val) = Finset.univ.image g := by
    ext i
    rw [B.mem_pool]
    constructor
    · obtain ⟨⟨b,j⟩,rfl⟩ := (Mark.site_bijective B.schedule.tape).2 i
      rw [lineNo,arm,B.arm_site]
      intro h
      have eq : b = a := Fin.ext (row_inj b.isLt a.isLt h)
      subst b
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      unfold g
      rw [lineNo,arm,B.arm_site]
  rw [trans,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

noncomputable def healthy (r : ℕ) := (B.pool r).filter f.Full
noncomputable def missing (r : ℕ) := (B.pool r).filter fun i => ¬f.Full i
noncomputable def loss (r : ℕ) := (B.missing f r).card

@[simp] theorem mem_healthy : i ∈ B.healthy f r ↔ B.lineNo i = r ∧ f.Full i := by
  simp [healthy]

@[simp] theorem mem_missing : i ∈ B.missing f r ↔ B.lineNo i = r ∧ ¬f.Full i := by
  simp [missing]

theorem account (hr : r ≤ 20) : (B.healthy f r).card + B.loss f r = s.width r := by
  rw [← B.pool_size hr]
  exact Finset.card_filter_add_card_filter_not f.Full

theorem loss_bound (a : r%2 = 1) (b : t%2 = 1) (ne : r ≠ t) :
    B.loss f r + B.loss f t ≤ s.ceiling - f.score := by
  have sep : Disjoint (B.missing f r) (B.missing f t) := by
    apply Finset.disjoint_left.mpr
    intro x h k
    exact ne ((B.mem_missing f |>.mp h).1.symm.trans (B.mem_missing f |>.mp k).1)
  have sub : (B.missing f r ∪ B.missing f t).image Subtype.val ⊆
      f.damaged (!B.schedule.tape.firstColor) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have bad : B.lineNo y % 2 = 1 ∧ ¬ f.Full y := by
      rcases Finset.mem_union.mp hy with h|h
      · obtain ⟨e,m⟩ := (B.mem_missing f).mp h
        exact ⟨e.symm ▸ a,m⟩
      · obtain ⟨e,m⟩ := (B.mem_missing f).mp h
        exact ⟨e.symm ▸ b,m⟩
    obtain ⟨odd,small⟩ := bad
    have ch := (row_range (B.arm y).isLt).2
    unfold lineNo at odd
    have ev : evenIdx y.val = (!B.schedule.tape.firstColor) :=
      B.second.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,show 11 ≤ (B.arm y).val by omega⟩)
    have := f.degree_le B.schedule.tape.capped y.property
    unfold Fold.Full at small
    exact Finset.mem_filter.mpr ⟨mem_side.mpr ⟨y.property,ev⟩,by omega⟩
  have h := (Finset.card_le_card sub).trans (f.damage_bound B.schedule.tape.capped _)
  rw [Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_union_of_disjoint sep,s.deficit] at h
  exact h

theorem unique_full (di : f.Full i) (dj : f.Full j) (line : B.lineNo i = B.lineNo j)
    (eq : f.graph.connectedComponentMk i = f.graph.connectedComponentMk j) : i = j :=
  B.only_visit f di dj (B.line_eq.mp line) eq

end SquareHP.Rails.Size.Program
