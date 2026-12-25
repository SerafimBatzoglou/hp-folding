module

public import SquareHP.Fourfold

/-! The three types of mobile blocks. The input to length j is the
    block immediately before group j, with the final block at groups. -/
@[expose] public section
namespace SquareHP.Rails

def Size.J (s : Size) : ℤ := 10^5*(((s.m:ℤ)+1)^2*s.tauZ^2)

def LegalMove (n : ℤ) := 4 ≤ n ∧ n % 2 = 0

theorem LegalMove.half {x w : ℤ} (a : 0 ≤ x) (b : x % 4 = 0) (c : 100 ≤ w) :
    LegalMove (x/2+2*w) := by unfold LegalMove; omega

theorem LegalMove.encode {n : ℤ} (h : LegalMove n) :
    ((4+2*(n/2-2).toNat : ℕ):ℤ) = n := by unfold LegalMove at h; omega

namespace Instance
variable (A : Instance)

def bridge : ℤ := (88*A.s.unitZ+A.s.lambdaZ)/2+2*A.s.wNat
def internalLength (j : ℕ) : ℤ := (A.flat (j-1)+A.flat j)/2+2*A.s.wNat

def desired (j : ℕ) : ℤ :=
  if j = 0 ∨ A.s.groups ≤ j then A.s.J
  else if A.offset j = 0 then
    if j < 10*A.s.m then A.bridge else A.s.J
  else A.internalLength j

theorem legal_J : LegalMove A.s.J := by
  have p : 0 < ((A.s.m:ℤ)+1)^2*A.s.tauZ^2 :=
    mul_pos (pow_pos (by omega) 2) (pow_pos A.tick_pos 2)
  unfold LegalMove Size.J
  omega

theorem legal_bridge : LegalMove A.bridge := by
  have := A.fixed.scale.pos
  have u : 0 < A.s.unitZ := this
  have := A.s.lambda_four
  have := A.s.eta_pos
  apply LegalMove.half _ _ (Int.ofNat_le.mpr A.s.weight_margin.1)
  · unfold Size.lambdaZ; omega
  omega

theorem internal_data {j : ℕ} (a : 0 < j) (b : j < A.s.groups) :
    LegalMove (A.internalLength j) ∧
      2*A.internalLength j = A.flat (j-1)+A.flat j+4*A.s.wNat := by
  have := A.flat_bounds (j := j-1) (by omega)
  have := A.flat_bounds b
  have p : 0 < A.s.unitZ := A.fixed.scale.pos
  unfold internalLength
  exact ⟨LegalMove.half (by omega) (by omega) (Int.ofNat_le.mpr A.s.weight_margin.1),by omega⟩

theorem legal (j : ℕ) : LegalMove (A.desired j) := by
  unfold desired
  split_ifs
  · exact A.legal_J
  · exact A.legal_bridge
  · exact A.legal_J
  exact (A.internal_data (by omega) (by omega)).1

theorem internal_desired {i j : ℕ} (m : i ∈ A.stock.I) (h : j+1 < A.stock.len i) :
    2*A.desired (A.start i+(j+1)) =
      A.flat (A.start i+j)+A.flat (A.start i+(j+1))+4*A.s.wNat := by
  have u := A.catalog.valid m h
  have k := (A.internal_data (by omega) u).2
  rw [show A.start i+(j+1)-1 = A.start i+j by omega] at k
  rw [desired,ite_eq_right (by omega),A.offset_start h,ite_eq_right (by omega)]
  exact k

end Instance
end SquareHP.Rails
