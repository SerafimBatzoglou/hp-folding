module
public import TriAPX.PatchScene

/-! Build a schedule from successive nonnegative leg lengths. The
five internal gaps must be positive, the exterior leads may be zero. -/
@[expose] public section
namespace TriAPX.Patch

structure Gaps where
  lead : ℤ
  above : ℤ
  X : ℤ
  G : ℤ
  Y₁ : ℤ
  Y₂ : ℤ
  enter : 0 ≤ lead
  travel : 0 < above
  first : 0 < X
  inner : 0 < G
  left : 0 < Y₁
  right : 0 < Y₂

namespace Gaps
variable (U : Gaps) (k : ℕ)

def a := U.lead.toNat+(text 2 k).s+U.above.toNat
def b := U.a k+(text 0 k).s+U.X.toNat
def ar := U.b k+(text 1 k).s+U.G.toNat
def pr := U.ar k+(text 0 k).s+U.Y₁.toNat
def br := U.pr k+(text 2 k).s+U.Y₂.toNat

def clock : Schedule k where
  p := U.lead.toNat
  a := U.a k
  b := U.b k
  ar := U.ar k
  pr := U.pr k
  br := U.br k
  s := U.br k+(text 1 k).s+U.lead.toNat
  over := by unfold a; have := U.travel; omega
  out := by unfold b; have := U.first; omega
  mid := by unfold ar; have := U.inner; omega
  west := by unfold pr; have := U.left; omega
  back := by unfold br; have := U.right; omega
  stop := Nat.le_add_right _ _

theorem read :
    ((U.clock k).p : ℤ) = U.lead ∧
    ((U.clock k).a : ℤ) = (U.clock k).p + ((text 2 k).s : ℤ) + U.above ∧
    (U.clock k).X = U.X ∧ (U.clock k).G = U.G ∧
    (U.clock k).Y₁ = U.Y₁ ∧ (U.clock k).Y₂ = U.Y₂ ∧
    ((U.clock k).s : ℤ) = (U.clock k).br + ((text 1 k).s : ℤ) + U.lead := by
  refine ⟨Int.toNat_of_nonneg U.enter,?_,?_,?_,?_,?_,?_⟩
  · change ((U.a k : ℕ) : ℤ) = ↑U.lead.toNat + _ + _
    unfold a
    have := U.travel
    omega
  · simp only [Schedule.X,clock,b]
    have := U.first
    omega
  · simp only [Schedule.G,clock,ar]
    have := U.inner
    omega
  · simp only [Schedule.Y₁,clock,pr]
    have := U.left
    omega
  · simp only [Schedule.Y₂,clock,br]
    have := U.right
    omega
  simp only [clock,Nat.cast_add,Int.toNat_of_nonneg U.enter]

end Gaps
end TriAPX.Patch
