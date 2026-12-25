module

public import SquareFold.CloseCounts

/-! Prefix counts immediately before and immediately after each
midpoint. The one-contact margin permits a strict interior on
one of the two rows of centers. -/
@[expose] public section
namespace SquareFold.Swing

structure CloseWindows (x y : ℕ → ℕ) (n top : ℕ) : Prop where
  interleave : ∀ i, i ≤ n → x i ≤ y i ∧ y i ≤ x i+1
  next : ∀ i, i < n → y i ≤ x (i+1)
  one : ∀ i, i ≤ top →
    x (i+(n-top)) ≤ x i + top + 1 ∧ y (i+(n-top)) ≤ y i + top + 1
  two : ∀ i m l t, 1 ≤ m → m ≤ n-top → 1 ≤ l → i+l ≤ top →
    t = l ∨ t+l = top+1 →
    (y (i+m) ≤ x i + t + 1 ∨
      x (i+(n-top)+l) + t ≤ y (i+m+l-1) + top) ∧
    (x (i+m) < y i + t ∨
      y (i+(n-top)+l) + t ≤ x (i+m+l-1) + top + 2)

namespace Arcs
open SquareHP Near
open Sites (Board)
variable {w : Word} {b : Board w} {U V : Finset ℤ} {n i j : ℕ}
  {u : ℤ} {v : ℕ → ℤ}

def afterAt (U : Finset ℤ) (v : ℕ → ℤ) (i : ℕ) := count U (v i+1)

namespace Indexed

theorem inner_counts (p : Indexed b U V u n v) (h : i < j) (k : j ≤ n) :
    loadAt U v i + (span U (v i) (v j+1)).card = afterAt U v j ∧
    afterAt U v i + (span U (v i+1) (v j)).card = loadAt U v j := by
  have := p.lt h k
  exact ⟨span_count _ (by omega),span_count _ (by omega)⟩

theorem close_windows {top : ℕ} (p : Indexed b U V u n v) (z : Low b top)
    (size : top < n) : CloseWindows (loadAt U v) (afterAt U v) n top := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i _
    have small : (span U (v i) (v i+1)).card ≤ 1 := by
      refine (Finset.card_le_card ?_).trans (four_span p.left (v i))
      intro x j
      obtain ⟨m,k,r⟩ := Finset.mem_filter.mp j
      exact Finset.mem_filter.mpr ⟨m,k,by omega⟩
    have eq : loadAt U v i + (span U (v i) (v i+1)).card = afterAt U v i :=
      span_count _ (by omega)
    omega
  · intro i l
    have := p.lt (i := i) (j := i+1) (by omega) (by omega)
    exact count_le _ (by omega)
  · intro i h
    let j := i+(n-top)
    have ij : i < j := by unfold j; omega
    have jn : j ≤ n := by unfold j; omega
    have := p.out ij jn
    have := p.toFrame.half_open z (p.lo (by omega)) (p.hi jn)
      (a := v i) (by unfold j at *; omega)
    have := p.gap ij.le jn
    have : afterAt U v i + (span U (v i+1) (v j+1)).card = afterAt U v j :=
      span_count _ (by have := p.lt ij jn; omega)
    change loadAt U v j ≤ _ ∧ afterAt U v j ≤ _
    omega
  intro i m l t hm cap hl hi choice
  let j := i+m
  let k := i+m+l-1
  let r := i+(n-top)+l
  have ij : i < j := by unfold j; omega
  have jk : j ≤ k := by unfold j k; omega
  have kr : k < r := by unfold k r; omega
  have rn : r ≤ n := by unfold r; omega
  have a := p.mid jk (by omega)
  have c := p.out (i := i) (j := r) (by omega) rn
  have d := p.toFrame.open_closed z (p.lo (by omega)) (p.hi rn)
    (c := v j) (d := v k) (a := v i) (e := v r) (l := l) (by unfold j k at *; omega) (by unfold r at *; omega) choice hl (by omega)
  obtain ⟨_,_⟩ := p.inner_counts ij (by omega)
  obtain ⟨_,_⟩ := p.inner_counts kr rn
  change (afterAt U v j ≤ _ ∨ loadAt U v r + t ≤ afterAt U v k + top) ∧
    (loadAt U v j < _ ∨ afterAt U v r + t ≤ loadAt U v k + top + 2)
  omega

end Indexed
end Arcs
end SquareFold.Swing
