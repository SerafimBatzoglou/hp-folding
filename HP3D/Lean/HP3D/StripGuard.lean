module

public import HP3D.StripTrack

/-! An empty bit interval on the outward side of each endpoint leaves the entire bridge slot free, including its infinite tail beyond the screen. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

def emptyRange (M a b : ℕ) := (M >>> a) % bit b == 0

def guardSlot (M x z : ℕ) : Bool :=
  if x = 0 then emptyRange M (429*z) 16 else emptyRange M (429*z+x+17) (16-x)

def pin (x z : ℕ) := x+16+429*z

def fits (M x y n : ℕ) : Bool :=
  decide (M < bit (429*n)) && guardSlot M x 0 && guardSlot M y (n-1)

variable {a b i M x y z n : ℕ} {v : Cell}

theorem pin_point (h : x ≤ 16) (z : ℕ) :
    point (pin x z) = pt x 0 z := by
  apply extCell <;> simp [point,pin] <;> omega

theorem excludes (e : emptyRange M a b = true) (h : M.testBit i)
    (l : a ≤ i) (r : i < a+b) : False := by
  have g := congrArg (fun t : ℕ => t.testBit (i-a)) (eq_of_beq e)
  simp [bit,Nat.shiftLeft_eq,show i-a<b by omega,Nat.add_sub_of_le l,h] at g

theorem guard_clear (g : guardSlot M x z = true) (h : v ∈ zone M)
    (u : v ∈ Bend.slot x z) : v=pt x 0 z := by
  obtain ⟨⟨l,r,_,_⟩,e⟩ := h
  obtain ⟨k,i,j,_,a⟩ := u
  have t : v 1 = 0 := a.resolve_right (by unfold Bend.endX; split <;> omega)
  have b : pixel v = (v 0+16).toNat + 429*z := by simp [pixel,t,k]
  have d : v 0 = x := by
    by_contra ne
    unfold guardSlot at g
    simp only [Bend.endX,Nat.cast_eq_zero] at i j
    split at g
    next ex =>
      rw [ite_eq_left ex] at i j
      exact excludes g e (by omega) (by omega)
    next ex =>
      rw [ite_eq_right ex] at i j
      exact excludes g e (by omega) (by omega)
  apply extCell <;> simp [t,k,d]

theorem fits_bay (g : fits M x y n = true) (p : 0<n) :
    zone M ⊆ bay x y 0 n := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at g
  intro v h
  have a := limit_bit g.1.1 h.2
  have b := h.1
  unfold pixel at a
  unfold screen at b
  refine ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,?_,?_⟩
  · exact guard_clear g.1.2 h
  rw [show (0:ℤ)+n-1=((n-1:ℕ):ℤ) by omega]
  exact guard_clear g.2 h

end Detour

end HP3D.Profile.Runs.Strip
