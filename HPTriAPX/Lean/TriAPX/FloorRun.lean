module
public import TriAPX.TurnGroup

/-! Two groups flanking the last, unmodified row. The left turn
has already been traversed when the floor row begins. -/
@[expose] public section
namespace TriAPX.Patch.Anchors
open Slots Finset
variable {k g : ℕ} {S : GuardScale k} {A : Anchors S}

namespace Turns
variable (G : Turns A g)

def footL := G.x false - G.span false - 10
def footR := G.x true - 10
def floorSteps (M T q : ℤ) := G.footR - G.footL + 2*M + (21+q)*T - 1
def cross (M T q : ℤ) := G.duration false + 10 + G.floorSteps M T q + 10

theorem separated : G.x false + 40 ≤ G.x true := by
  have l := A.bounds false _ (mem_range.mp (G.sub false (G.endpoints false).1))
  have r := A.bounds true _ (mem_range.mp (G.sub true (G.endpoints true).1))
  have := S.ample
  simp only [x,Bool.false_eq_true,ite_false,ite_true] at *
  omega

theorem positive {M T q : ℤ} (space : 1000000*((g : ℤ)+1)*S.E ≤ T)
    (big : 0 ≤ M) (rows : 47 ≤ q) :
    1 ≤ G.floorSteps M T q ∧ G.duration false < G.cross M T q := by
  have := G.short false space
  have := G.separated
  have : 0 ≤ (21+q)*T := mul_nonneg (by omega) (by omega)
  unfold cross floorSteps footR footL
  omega

theorem cost {M T q : ℤ} (space : 1000000*((g : ℤ)+1)*S.E ≤ T)
    {i j : ℕ} (r : i ∈ G.indices true) (l : j ∈ G.indices false) :
    G.cross M T q + G.duration true ≤ A.x true i - A.x false j + 2*M + (22+q)*T := by
  have := G.short false space
  have := G.short true space
  have := (G.limits true r).1
  have := (G.limits false l).1
  have a := G.displacement true r
  have b := G.displacement false l
  simp only [ite_true,Bool.false_eq_true,ite_false] at a b
  unfold cross floorSteps footR footL
  rw [show (22+q)*T = (21+q)*T+T by ring]
  omega

end Turns

namespace Insert

structure Run (I : A.Insert) (n : ℕ) (M T q : ℤ) where
  G : Turns A (100*n)
  space : 1000000*(((100*n : ℕ) : ℤ)+1)*S.E ≤ T
  big : 0 ≤ M
  rows : 47 ≤ q
  cut : ℕ
  times : ∀ f i (h : i ∈ G.indices f),
    (I.data.pos ⟨f,⟨i,mem_range.mp (G.sub f h)⟩⟩ : ℤ) =
      (cut : ℤ) + (if f then G.cross M T q else 0) + G.arrival f i + 1

end Insert
end TriAPX.Patch.Anchors
