module
public import TriAPX.FloorRead

/-! Final groups of turns in Section 8. Distances and times are in
lattice steps. The offset of the first socket is zero on either side. -/
@[expose] public section
namespace TriAPX.Patch.Anchors
open Slots Finset
variable {k : ℕ} {S : GuardScale k} {A : Anchors S} {g : ℕ}

structure Turns (A : Anchors S) (g : ℕ) where
  pos : 1 ≤ g
  fits : ∀ f, g ≤ A.n f
  spaced : ∀ f i, A.n f-g ≤ i → i < A.n f →
    (if f then A.x f i-A.x f (A.n f-g) else A.x f (A.n f-g)-A.x f i) =
      1000*S.E*((i-(A.n f-g) : ℕ) : ℤ)

namespace Turns
variable (G : Turns A g) (f : Bool)
def first (_ : Turns A g) (f : Bool) := A.n f-g
def indices := Ico (G.first f) (A.n f)
def x := A.x f (G.first f)
def shift (i : ℕ) := 1000*S.E*((i-G.first f : ℕ) : ℤ)
def extra (i : ℕ) := A.delay f i - A.delay f (G.first f)
def arrival (i : ℕ) := G.shift f i + G.extra f i
def span := G.shift f (A.n f-1) + A.width f (A.n f-1)
def duration := G.span f + G.extra f (A.n f)

theorem endpoints : G.first f ∈ G.indices f ∧ A.n f-1 ∈ G.indices f := by
  have := G.pos
  have := G.fits f
  simp only [indices,first,mem_Ico]
  omega

theorem count : (G.indices f).card = g := by
  rw [indices,Nat.card_Ico,first]
  have := G.fits f
  omega

theorem sub : G.indices f ⊆ range (A.n f) :=
  fun _ h => mem_range.mpr (mem_Ico.mp h).2

theorem displacement {i : ℕ} (h : i ∈ G.indices f) :
    (if f then A.x f i-G.x f else G.x f-A.x f i) = G.shift f i :=
  G.spaced f i (mem_Ico.mp h).1 (mem_Ico.mp h).2

theorem delays {i : ℕ} (h : i ∈ G.indices f) :
    0 ≤ G.extra f i ∧ G.extra f i + A.width f i ≤ G.extra f (A.n f) ∧
    G.extra f (A.n f) ≤ S.B₀ := by
  have := A.mono f (mem_Ico.mp h).1
  have := (A.prefix_cost f i (mem_Ico.mp h).2).2
  have := (A.small f).2
  have := A.nonneg f (G.first f)
  simp only [extra,total] at *
  omega

theorem limits {i : ℕ} (h : i ∈ G.indices f) :
    0 ≤ G.shift f i ∧ G.shift f i+A.width f i ≤ G.span f := by
  have := S.ample
  have := S.reserve
  have l := (mem_Ico.mp h).2
  have p : 0 ≤ G.shift f i := mul_nonneg (by omega) (by omega : (0 : ℤ) ≤ ((i-G.first f : ℕ) : ℤ))
  have endMem := (G.endpoints f).2
  refine ⟨p,?_⟩
  by_cases e : i = A.n f - 1
  · rw [e]; exact le_rfl
  have u := A.spaced f i (A.n f-1) (by omega) (mem_Ico.mp endMem).2
  have a := G.displacement f h
  have b := G.displacement f endMem
  have := G.delays f h
  have t : 0 ≤ A.width f (A.n f-1) := by unfold width; omega
  unfold span
  split_ifs at a b u <;> omega

theorem window {i : ℕ} (h : i ∈ G.indices f) :
    0 ≤ G.arrival f i ∧ G.arrival f i+2*A.width f i ≤ G.duration f := by
  have := G.limits f h
  have := G.delays f h
  unfold arrival duration
  omega

theorem short {T : ℤ} (space : 1000000*((g : ℤ)+1)*S.E ≤ T) :
    100 ≤ T ∧ 0 ≤ G.span f ∧ G.span f ≤ G.duration f ∧ 100*G.duration f ≤ T := by
  have h := G.fits f
  have := G.pos
  have := S.ample
  have := S.reserve
  have l := G.delays f (G.endpoints f).2
  have z : 0 ≤ A.width f (A.n f-1) := by unfold width; omega
  have p : 0 ≤ G.shift f (A.n f-1) := (G.limits f (G.endpoints f).2).1
  have b : G.shift f (A.n f-1) ≤ 1000*S.E*(g : ℤ) :=
    mul_le_mul_of_nonneg_left (by unfold first; omega) (by omega)
  rw [show 1000000*((g : ℤ)+1)*S.E = 1000000*S.E*g + 1000000*S.E by ring,
    show 1000000*S.E*(g : ℤ) = 1000*(1000*S.E*g) by ring] at space
  unfold duration span
  omega

end Turns
end TriAPX.Patch.Anchors
