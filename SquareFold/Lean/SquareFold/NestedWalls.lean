module

public import SquareFold.NestedGlue

/-! Midpoint rows may use rank n, the first midpoint one period later.
A row never contains both copies of that midpoint. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near
open Sites (Board)
variable {w : Word} {b : Board w} {U V : Finset ℤ} {n i j r s : ℕ}
    {u x : ℤ} {v : ℕ → ℤ}

def wall (v : ℕ → ℤ) (i j : ℕ) := (Finset.Icc i j).image v

namespace Indexed
variable (p : Indexed b U V u n v)
include p

theorem period_gap (lt : i < j) (hi : j ≤ n) (short : j < i+n) :
    Gap (v i) (v j) ∧ v j+4 ≤ v i+b.n := by
  rcases hi.eq_or_lt with rfl|h
  · have k := p.lt (i := 0) (j := i) (by omega) lt.le
    obtain ⟨⟨_,_⟩,_⟩ := p.right _ (p.mem _ (by omega)) _ (p.mem _ lt) k
    have := b.even
    rw [p.last,← p.start]
    unfold Gap
    omega
  exact p.right _ (p.mem _ (lt.trans h)) _ (p.mem _ h) (p.lt lt hi)

theorem parity_start (hi : i ≤ n) :
    (v i-u)%2 = 0 := by
  rcases hi.eq_or_lt with rfl|h
  · rw [p.last,add_sub_cancel_left]; exact b.even
  rcases Nat.eq_zero_or_pos i with rfl|k
  · simp [p.start]
  have := (p.period_gap k hi (by omega)).1.2
  rwa [p.start] at this

theorem center_even (hx : x ∈ U) (pos : 0 < n) : (x-u)%2 = 0 := by
  have := p.parity x hx _ (p.mem 0 pos)
  rwa [p.start] at this

theorem wall_size (_le : i ≤ j) (hi : j ≤ n) : (wall v i j).card = j+1-i := by
  have inj : Set.InjOn v (Finset.Icc i j) := by
    intro a m c k eq
    have := Finset.mem_Icc.mp m
    have := Finset.mem_Icc.mp k
    rcases lt_trichotomy a c with l|l|l
    · exact ((p.lt l (by omega)).ne eq).elim
    · exact l
    exact ((p.lt l (by omega)).ne eq.symm).elim
  rw [wall,Finset.card_image_of_injOn inj,Nat.card_Icc]

theorem wall_row (_le : i ≤ j) (hi : j ≤ n) (short : j < i+n) :
    Row b false (wall v i j) := by
  constructor
  · intro x m y h lt
    obtain ⟨r,a,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨s,c,rfl⟩ := Finset.mem_image.mp h
    have := Finset.mem_Icc.mp a
    have := Finset.mem_Icc.mp c
    have rs : r < s := by
      by_contra! bad
      exact lt.not_ge (p.le bad (by omega))
    exact p.period_gap rs (by omega) (by omega)
  intro x m
  obtain ⟨r,a,rfl⟩ := Finset.mem_image.mp m
  have := Finset.mem_Icc.mp a
  by_cases eq : r = n
  · rw [eq,p.last,← p.start]
    exact (p.partner.2 _ (p.mem _ (by omega))).plus
  exact p.partner.2 _ (p.mem _ (by omega))

theorem wall_bounds (hi : j ≤ n) (m : x ∈ wall v i j) :
    v i ≤ x ∧ x ≤ v j ∧ (x-u)%2 = 0 := by
  obtain ⟨r,a,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨lo,le⟩ := Finset.mem_Icc.mp a
  exact ⟨p.le lo (le.trans hi),p.le le hi,p.parity_start (le.trans hi)⟩

theorem room (lt : i < j) (hi : j ≤ n) (outer : Bool)
    (open_end : outer = false → j < i+n) :
    v j+4 ≤ v i+b.n+(if outer then 4 else 0) := by
  cases outer with
  | false => simpa using (p.period_gap lt hi (open_end rfl)).2
  | true =>
    have := p.lo (i := i) (by omega)
    have := p.hi hi
    simp only [ite_true]
    omega

end Indexed
end SquareFold.Swing.Arcs
