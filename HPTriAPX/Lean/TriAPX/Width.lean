module
public import TriAPX.Bounds

/-! The only clean components with more than six sites have axial
width at most one. This conclusion does not assume a preferred axis. -/
@[expose] public section
namespace TriAPX
open Finset

def smallTriangle : Finset Site :=
  {(0,0),(0,1),(1,0),(1,1),(2,0),(0,2)}

theorem smallTriangle_card : smallTriangle.card = 6 := by decide +kernel

theorem smallTriangle_mem (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ 2) :
    (x,y) ∈ smallTriangle := by
  simp only [smallTriangle,mem_insert,mem_singleton,Prod.mk.injEq]
  omega

variable {X : Finset Site} {a b c d l h : ℤ}

theorem Bounds.width (r : Bounds X a b c d l h) (s : Sharp X) (di : Diamond X)
    (big : 6 < X.card) : b ≤ a+1 ∨ d ≤ c+1 ∨ h ≤ l+1 := by
  by_contra bad
  have low : l ≤ b-c-3 := by
    by_contra bv
    have sm : X.card ≤ smallTriangle.card := by
      refine card_le_card_of_injOn (fun z => (b-z.1,z.2-c)) ?_ ?_
      · intro z hz
        have := r.member hz
        exact smallTriangle_mem _ _ (by omega) (by omega) (by omega)
      intro u _ v _ e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (by omega) (by omega)
    rw [smallTriangle_card] at sm
    omega
  have high : a-d+3 ≤ h := by
    by_contra bv
    have sm : X.card ≤ smallTriangle.card := by
      refine card_le_card_of_injOn (fun z => (z.1-a,d-z.2)) ?_ ?_
      · intro z hz
        have := r.member hz
        exact smallTriangle_mem _ _ (by omega) (by omega) (by omega)
      intro u _ v _ e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (by omega) (by omega)
    rw [smallTriangle_card] at sm
    omega
  let x := max (a+1) (c+l+2)
  let y := max (c+1) (x-h+1)
  exact r.no_inner s di x y (by unfold x; omega) (by unfold y x; omega)
    (by unfold y x; omega)

theorem Fold.clean_width {w : Word} (f : Fold w) (cap : Isolated w)
    (clean : Clean f.ports f.black X) (big : 6 < X.card) :
    ∃ a b c d l h, Bounds X a b c d l h ∧ (b ≤ a+1 ∨ d ≤ c+1 ∨ h ≤ l+1) := by
  obtain ⟨a,b,c,d,l,h,r⟩ := bounds_exist clean.joined.ne
  exact ⟨a,b,c,d,l,h,r,r.width (clean.sharp (f.external cap)) (f.diamond cap clean) big⟩

end TriAPX
