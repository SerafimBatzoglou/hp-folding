module

public import SquareHP.Arch

/-! Nesting and clearance of the actual closed supports of the exterior runs. -/
@[expose] public section
namespace SquareHP.Draw
variable {a b R i j n : ℤ} {p : Site} (span : a < b) (big : 2 ≤ R)
include span big

theorem arch_order (u : i ≤ 18) (v : j ≤ 18)
    (h : arch a b R i p) (k : arch a b R j p) : i = j := by
  dsimp only [arch,horiz,vert] at h k
  omega

theorem turn_apart (u : i ≤ 18) (h : arch a b R i p) (k : turnBack b R p) : False := by
  dsimp only [arch,turnBack,horiz,vert] at h k
  omega

theorem trail_apart (l : 0 ≤ i) (u : i ≤ 18) (v : j ≤ 1)
    (h : arch a b R i p) (k : trail a n j p) : False := by
  dsimp only [arch,horiz,vert,trail] at h k
  omega

omit span big in
theorem arch_meets (u : i ≤ 18) (h : arch a b R i p)
    (x : a ≤ p.1) (y : p.1 ≤ b) (z : p.2 < R) :
    p = (b,i) ∨ p = (a,i+2) := by
  dsimp only [arch,horiz,vert] at h
  rw [Prod.ext_iff,Prod.ext_iff]
  omega

omit span in
theorem turn_meets (h : turnBack b R p) (y : p.1 ≤ b) :
    p = (b,20) ∨ p = (b,19) := by
  dsimp only [turnBack,horiz,vert] at h
  rw [Prod.ext_iff,Prod.ext_iff]
  omega

end SquareHP.Draw
