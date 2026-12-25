module

public import SquareFold.Surplus
public import SquareFold.SurplusTable
public import SquareFold.Omissions
public import SquareFold.SpacedScore

/-! Recover the actual linear term from the overlap count. It is enough
to use the new bound in the larger reading when it has seven marks. -/
@[expose] public section
namespace SquareFold.Middle
open Large

variable {m N L t W : ℤ} {s : Ledger m N L t}

def Extra (s : Ledger m N L t) : Prop :=
  let r := 6*(s.u+(runPairs s.xs s.ys:ℤ)-m)
  (7 ≤ s.q₁ → s.q₁^2+s.q₁ ≤ 2*s.G₁+r) ∧
  (7 ≤ s.q₂ → s.q₂^2+s.q₂ ≤ 2*s.G₂+r)

theorem larger {J q u : ℤ} (lo : 13 ≤ u) (big : u ≤ 2*q)
    (upper : q^2+q ≤ 12*u-3*J) :
    (u-23)^2 ≤ 529-12*J := by
  linarith only [upper,mul_nonneg (show 0 ≤ 2*q-u by omega) (show 0 ≤ 2*q+u+2 by omega)]

theorem extra_bound (low : t < W) (pos : 0 < L) (e : Extra s) (mat : Both s) :
    let J := j m N L (2*W-1) s.b s.a
    12*J ≤ 529 ∧ s.u ≤ surplusCap J := by
  intro J
  have := s.cover
  have := s.order
  have mono := mul_le_mul_of_nonneg_right (show 2*t+1 ≤ 2*W-1 by omega)
    (show 0 ≤ s.a+s.b by omega)
  by_cases small : s.u ≤ 12
  · obtain ⟨x,y⟩ := both_credits low pos s
    have sqr : (s.u-27)^2 ≤ 729-12*J := by
      have z : s.q₁^2+s.q₂^2-3*s.u ≤ 24*s.u-6*J := by
        dsimp only [J]
        linarith only [x,y,s.marked,mat.first,mat.second]
      rw [← s.marked] at z ⊢
      linarith only [z,sq_nonneg (s.q₁-s.q₂)]
    have cut : 12*J ≤ 529 := by
      linarith only [sqr,mul_nonneg (show 0 ≤ 12-s.u by omega) (show 0 ≤ 42-s.u by omega)]
    exact ⟨cut,by unfold surplusCap root; omega⟩
  have u := s.marked
  have sqr : (s.u-23)^2 ≤ 529-12*J := by
    rcases le_total s.q₂ s.q₁ with x|x
    · apply larger (q := s.q₁) (by omega) (by omega)
      unfold J j
      linarith only [mono,e.1 (by omega),cancel s.inserts s.markedInserts₁,s.adjustment]
    apply larger (q := s.q₂) (by omega) (by omega)
    unfold J j
    linarith only [mono,e.2 (by omega),cancel s.inserts s.markedInserts₂,s.adjustment]
  have := lower_root sqr
  have := sq_nonneg (s.u-23)
  unfold surplusCap
  omega

end SquareFold.Middle

namespace SquareFold.Units
open SquareHP

theorem Products.extra {w : Word} {s t : Finset (Idx w)} {v m : ℤ}
    (h : Products s t v) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) : Middle.Extra (h.ledger ord ms mt) := by
  have z := Large.runs_min h.xs h.ys
  have a := h.totalX
  have b := h.totalY
  have bound (u : Bool) :
      let q := ((marks (X u s) (Y u t)).card:ℤ)
      7 ≤ q → q^2+q ≤ 2*cost s t u + 6*((edges s t).card+(Large.runPairs h.xs h.ys:ℤ)-m) := by
    intro q lo
    let p := matrix (X u s) (Y u t)
    have nn := mul_nonneg (show 0 ≤ 3*q-20 by omega) (add_nonneg p.ha p.hb)
    have d := degree_one u s t
    have o := p.exact_overlap (Int.ofNat_le.mpr (long_le _ _)) (Int.ofNat_le.mpr (long_le _ _))
    change 7 ≤ ((marks (X u s) (Y u t)).card:ℤ) at lo
    simp only [q,p,cost] at nn d o ⊢
    omega
  exact ⟨bound false,bound true⟩

end SquareFold.Units
