module

public import SquareFold.MixedGroups

/-! Two refinements of the mixed tables at 22. In the equality
case the empty interval includes both blocked margins. The joint
test bounds all center pairs in the presence of an empty interval. -/
@[expose] public section
namespace SquareFold.Mixed
open Swing.Arcs.Proof

def Firm (X Y : ℕ → ℕ) (i e : ℕ) := Y (i+e) ≤ X i

def FirmCell (n a k e j g : ℕ) :=
  ∀ {X Y}, Wheel X Y n a → NoRoutes X Y n k → Firm X Y 0 e → Firm X Y j g → False

def FirmGrid (n a k z : ℕ) :=
  FirmCell n a k z 0 z ∧ ∀ e, e < z → ∀ m, m < n-z → FirmCell n a k e (e+1+m) (z-1-e)

def JointCell (n a k e L i j h : ℕ) :=
  ∀ {X Y}, Wheel X Y n a → NoRoutes X Y n k → Flat X Y 0 e →
    Lock X Y n a (if h = 0 then j else i) (if h = 0 then L+1 else h) →
    Lock X Y n a j (L+1-h) → False

def JointGrid (n a k e L : ℕ) :=
  ∀ j, j < n → ∀ i, i < j+1 → ∀ h, h < L+1 → JointCell n a k e L i j (if i = j then 0 else h)

variable {X Y : ℕ → ℕ} {n a k e i j h L : ℕ}

theorem Firm.seed (p : Firm X Y i e) (n : ℕ) (ok : decide (i+e < n) = true) :
    Le X Y n i (i+e+n) 64 := by
  have := of_decide_eq_true ok
  unfold Le Firm at *
  simp [Swing.Arcs.Proof.read,show i < n by omega]
  omega

theorem JointGrid.pair (g : JointGrid n a k e L) (w : Wheel X Y n a)
    (q : NoRoutes X Y n k) (p : Flat X Y 0 e) (hi : i < n) (hj : j < n) :
    peak X Y i ≤ L ∧ (i ≠ j → peak X Y i + peak X Y j ≤ L) := by
  have single (v) (hv : v < n) : peak X Y v ≤ L := by
    by_contra! h
    have l := lock w hv (show 0 < L+1 by omega) h
    exact g v hv v (by omega) 0 (by omega) w q p (by simpa using l) (by simpa using l)
  have pair (u v) (lt : u < v) (hv : v < n) : peak X Y u + peak X Y v ≤ L := by
    have hu : u < n := by omega
    have l := single u hu
    have r := single v hv
    by_contra! bad
    have pos : 0 < peak X Y u := by omega
    have z := g v hv u (by omega) (peak X Y u) (by omega) w q p
    rw [ite_eq_right lt.ne] at z
    apply z
    · rw [ite_eq_right pos.ne',ite_eq_right pos.ne']
      exact lock w hu pos le_rfl
    exact lock w hv (by omega) (by omega)
  refine ⟨single _ hi,fun ne => ?_⟩
  rcases lt_or_gt_of_ne ne with h|h
  · exact pair _ _ h hj
  rw [add_comm]
  exact pair _ _ h hi

end SquareFold.Mixed
