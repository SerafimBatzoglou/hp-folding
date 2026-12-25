module

public import SquareFold.RowTruth

/-! Charge an edge to its lower row. Only the two current rows matter. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP
variable {w : Word} {H : ℕ} {r : ℕ → Row w} {p : Idx w → ℕ × ℕ}

def touches (a b : Row w) (i j : Idx w) : Prop :=
  ((a i).here ∧ (a j).here ∧ ((a i).x+1 = (a j).x ∨ (a j).x+1 = (a i).x)) ∨
  ((a i).here ∧ (b j).here ∧ (a i).x = (b j).x) ∨
  ((a j).here ∧ (b i).here ∧ (a j).x = (b i).x)

instance (a b : Row w) (i j : Idx w) : Decidable (touches a b i j) := by
  unfold touches
  infer_instance

def gain (a b : Row w) :=
  ∑ ij ∈ hs w ×ˢ hs w, if ij.1.val+1 < ij.2.val ∧ touches a b ij.1 ij.2 then 1 else 0

def price (r : ℕ → Row w) (H : ℕ) :=
  ∑ y ∈ Finset.range H, gain (r y) (r (y+1))

theorem Records.touches_iff (a : Records r H p) {y : ℕ} (b : y < H) (i j : Idx w) :
    touches (r y) (r (y+1)) i j ↔
      unit (sites p i) (sites p j) ∧ min (p i).2 (p j).2 = y := by
  simp only [unit,sites]
  constructor
  · rintro (⟨u,v,e⟩|⟨u,v,e⟩|⟨u,v,e⟩)
    · rw [a.x b.le u,a.x b.le v] at e
      rw [a.here _ b.le] at u v
      omega
    · rw [a.x b.le u,a.x b v] at e
      rw [a.here _ b.le] at u
      rw [a.here _ b] at v
      omega
    rw [a.x b.le u,a.x b v] at e
    rw [a.here _ b.le] at u
    rw [a.here _ b] at v
    omega
  rintro ⟨h,m⟩
  rcases lt_trichotomy (p i).2 (p j).2 with l|e|g
  · have u := (a.here _ b.le i).mpr (by omega)
    have v := (a.here _ b j).mpr (by omega)
    exact .inr (.inl ⟨u,v,by rw [a.x b.le u,a.x b v]; omega⟩)
  · have u := (a.here _ b.le i).mpr (by omega)
    have v := (a.here _ b.le j).mpr (by omega)
    exact .inl ⟨u,v,by rw [a.x b.le u,a.x b.le v]; omega⟩
  have u := (a.here _ b.le j).mpr (by omega)
  have v := (a.here _ b i).mpr (by omega)
  exact .inr (.inr ⟨u,v,by rw [a.x b.le u,a.x b v]; omega⟩)

theorem Records.exact_price (a : Records r H p) : price r H = contacts w (sites p) := by
  have count (s : Finset (Idx w × Idx w)) : s.card = ∑ _ ∈ s, (1 : ℕ) := by simp
  change price r H = ((hs w ×ˢ hs w).filter
    fun ij => ij.1.val+1 < ij.2.val ∧ unit (sites p ij.1) (sites p ij.2)).card
  unfold price gain
  rw [count,Finset.sum_filter,Finset.sum_comm]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  let y := min (p i).2 (p j).2
  have b : y < H := (min_le_left _ _).trans_lt (a.band i).2
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_range.mpr b)]
  · simp only [a.touches_iff b,y,and_true]
  intro z mem ne
  have d : min (p i).2 (p j).2 ≠ z := Ne.symm ne
  simp only [a.touches_iff (Finset.mem_range.mp mem),d,and_false,ite_false]

end SquareFold.Sweep
