module

public import SquareHP.Slots
import Mathlib.Tactic.Ring

/-! Integer parameters of the literal spacer schedule. Quarter units
    encode Z and FZ. Every even movement at least four is available. -/
@[expose] public section
namespace SquareHP.Rails

def Legal (d : ℕ) := 4 ≤ d ∧ d%2 = 0

theorem legal_square {d : ℕ} (h : Legal d) : Legal (d^2) := by
  have a := Nat.pow_le_pow_left h.1 2
  have b : (d^2)%2 = 0 := by rw [sq,Nat.mul_mod,h.2]
  exact ⟨by omega,b⟩

namespace Size
variable (s : Size)

def wNat := s.scaleW.toNat

theorem big : 100 ≤ s.wNat := by
  have a : 118 ≤ s.ordinaryMass := by
    have := s.lower
    unfold ordinaryMass largest guards anchor
    omega
  have := s.scale_margin
  unfold wNat
  omega

theorem legal_V {j l : ℕ} (h : j ≤ s.countF l) (u : ℕ) :
    Legal (s.V j u).toNat := by
  have pos := (s.V_bounds h u).2.2
  have even : s.V j u % 2 = 0 := by
    unfold V codeWidth Code.width
    rw [s.quarter]
    rw [show 2500*s.ordinaryMass*((s.groups : ℤ)+1)^2 +
        10*s.ordinaryMass*signedCode j u =
        2*(1250*s.ordinaryMass*((s.groups : ℤ)+1)^2 +
        5*s.ordinaryMass*signedCode j u) by ring]
    omega
  unfold Legal
  omega

def codeLength (r j u : ℕ) :=
  let v := (s.V j u).toNat
  if r = 2 then v else if r = 1 ∨ r = 3 then v^2-v else 3*v

theorem legal_code {j l : ℕ} (h : j ≤ s.countF l) (r u : ℕ) :
    Legal (s.codeLength r j u) := by
  have a := s.legal_V h u
  have b := legal_square a
  have c := Nat.mul_le_mul_left (s.V j u).toNat a.1
  rw [← sq] at c
  unfold codeLength
  dsimp only
  unfold Legal at *
  split_ifs <;> omega

theorem inner_code {j l : ℕ} (h : j ≤ s.countF l) (u : ℕ) {r : ℕ} (row : r = 1 ∨ r = 3) :
    (s.V j u)^2 - s.V j u ≤ (s.codeLength r j u : ℤ) := by
  have pos := (s.V_bounds h u).2.2
  have eq : ((s.V j u).toNat : ℤ) = s.V j u := by omega
  have c : (((s.V j u).toNat ^ 2 : ℕ) : ℤ) = (s.V j u)^2 := by rw [Nat.cast_pow,eq]
  simp only [codeLength,ite_eq_right (show r ≠ 2 by omega),ite_eq_left row]
  omega

/-- At a legal scale, encode Z/4-1, FZ/4, each mobile radius times Z/2
    and the excess of each mobile half-movement over two. -/
structure Plan where
  size : Size
  scale : ℕ
  frames : ℕ
  radii : ℕ → ℕ
  moves : ℕ → Bool → ℕ

namespace Plan
variable (P : Plan)

def Z := 4*(P.scale+1)
def FZ := 4*P.frames
def z (l j : ℕ) := if l = 4 then 25*P.Z else if l = 16 then 75*P.Z else 2*P.radii j
def rise := P.size.wNat+4

def activation (l r j : ℕ) :=
  if r = 2 then 118
  else if r = 1 ∨ r = 3 then (P.z l j)^2+118+2*P.rise+2
  else 4*(P.z l j+1)+2*P.rise-118

def movement (l j : ℕ) (last : Bool) :=
  if l = 10 then 4 + 2*P.moves j last
  else (if j = 0 ∨ j = 4 then 150*P.Z
    else if j = 2 then P.FZ/2 + 1100*P.Z
    else 200*P.Z) + 2*P.size.wNat

def link (l : ℕ) :=
  if l = 4 then 225*P.Z + 1000*P.size.wNat
  else if l = 16 then 325*P.Z + 5000*P.size.wNat
  else 1250*P.Z + 3000*P.size.wNat

theorem legal_activation (l r j : ℕ) : Legal (P.activation l r j) := by
  have z2 : (P.z l j)%2 = 0 := by unfold z Z; split_ifs <;> omega
  have sq2 : ((P.z l j)^2)%2 = 0 := by rw [sq,Nat.mul_mod,z2]
  have := P.size.big
  unfold Legal activation rise
  split_ifs <;> omega

theorem legal_move (l j : ℕ) (b : Bool) : Legal (P.movement l j b) := by
  unfold Legal movement Z FZ
  split_ifs <;> omega

theorem legal_link (l : ℕ) : Legal (P.link l) := by
  unfold Legal link Z
  split_ifs <;> omega

end Plan
end Size
end SquareHP.Rails
