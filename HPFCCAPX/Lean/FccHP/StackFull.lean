module

public import FccHP.StackEnds

/-! A retained visit requires filled lanes at three heights.
Only the central visit needs any mark hypothesis. -/
@[expose] public section
namespace FccHP.Stack
open Route
variable {w : Word} {f : Fold w} {i j u v u' v' x y z : ℤ}
namespace Grid
variable {G : Grid}

def Filled (G : Grid) (f : Fold w) (i u v : ℤ) := (G.visit i u v).black ⊆ f.black

theorem Filled.row (m : G.Filled f i u v) (lo : G.atX (i-1) ≤ x) (hi : x ≤ G.atX (i+1)) :
    Black f x (height i u) v :=
  m (Finset.mem_image.mpr ⟨x, Finset.mem_Icc.mpr ⟨lo,hi⟩,rfl⟩)

def prevU (i u : ℤ) := u+1-i%2
def nextU (i u : ℤ) := u-i%2

theorem prev_height (i u : ℤ) : height (i-1) (prevU i u) = height i u+1 := by
  unfold prevU height
  omega

theorem next_height (i u : ℤ) : height (i+1) (nextU i u) = height i u-1 := by
  unfold nextU height
  omega

def FilledAround (G : Grid) (f : Fold w) (i u v : ℤ) :=
  ∀ z, v-1 ≤ z → z ≤ v+1 →
    G.Filled f i u z ∧ G.Filled f (i-1) (prevU i u) z ∧ G.Filled f (i+1) (nextU i u) z

theorem FilledAround.full (m : G.FilledAround f i u v) :
    Full f (G.atX (i-1)) (G.atX i) (G.atX (i+1)) (height i u) v := by
  refine ⟨G.before i,G.gap i,?_,?_,?_⟩
  · exact fun _ _ lo hi a b => (m _ a b).1.row lo hi
  · intro x z lo hi a b
    rw [← prev_height]
    apply (m _ a b).2.1.row
    · have := G.before (i-1); omega
    · rw [sub_add_cancel]; exact hi
  · intro x z lo hi a b
    rw [← next_height]
    apply (m _ a b).2.2.row
    · rw [add_sub_cancel_right]; exact lo
    · have := G.gap (i+1); omega

end Grid
end FccHP.Stack
