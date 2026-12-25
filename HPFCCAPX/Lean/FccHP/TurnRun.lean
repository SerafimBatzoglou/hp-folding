module

public import FccHP.OppositeTurn

/-! A bounded run of axial turns between two throughs has a unique
pairing starting at the first site after the left through. -/
@[expose] public section
namespace FccHP
variable {w : Word} {f : Fold w} {x y v : Site} {i j t : ℤ}

def onRow (x v : Site) (i : ℤ) := x+i • v

theorem onRow.shift (x v : Site) (i j : ℤ) :
    onRow x v (i+j) = onRow x v i+j • v := by rw [onRow,onRow,add_zsmul,add_assoc]

theorem onRow.next (x v : Site) (i : ℤ) : onRow x v (i+1) = onRow x v i+v := by
  rw [shift,one_zsmul]

theorem onRow.prev (x v : Site) (i : ℤ) : onRow x v (i-1) = onRow x v i-v := by
  rw [sub_eq_add_neg,shift,neg_zsmul,one_zsmul,sub_eq_add_neg]

theorem onRow.project (axis : v ∈ dirs) (x : Site) (i : ℤ) :
    dot (onRow x v i) v = dot x v + 2*i := by
  rw [onRow,dot_add,dot_zscale,dot_self axis]; omega

theorem onRow.injective (axis : v ∈ dirs) (eq : onRow x v i = onRow x v j) : i = j := by
  have h := onRow.project axis x i
  rw [eq,onRow.project axis] at h
  omega

theorem onRow.adj (edge : Adj x y) (v : Site) (i : ℤ) :
    Adj (onRow x v i) (onRow y v i) := by
  rwa [Adj,onRow,onRow,add_sub_add_right_eq_sub]

namespace Fold

def TurnAt (f : Fold w) (x v : Site) (i : ℤ) :=
  f.PPBond (onRow x v i) (onRow x v (i+1))

theorem turn_step (axis : v ∈ dirs) (atSite : f.AxialTurn (onRow x v t) v) :
    f.TurnAt x v t ↔ ¬f.TurnAt x v (t-1) := by
  unfold TurnAt
  rw [sub_add_cancel]
  constructor
  · intro h g
    have eq := onRow.injective axis (h.unique g.symm)
    omega
  · intro no
    rw [onRow.next]
    rcases atSite with h|h
    · exact h
    · exact (no (by rw [onRow.prev]; exact h.symm)).elim

def Tiled (f : Fold w) (x v : Site) (i j : ℤ) :=
  (j-i)%2 = 1 ∧ ∀ t : ℤ, i ≤ t → t < j → (f.TurnAt x v t ↔ (t-i)%2 = 1)

theorem tile (axis : v ∈ dirs) (lt : i < j) (start : ¬f.TurnAt x v i)
    (stop : ¬f.TurnAt x v (j-1))
    (inside : ∀ t : ℤ, i < t → t < j → f.AxialTurn (onRow x v t) v) :
    f.Tiled x v i j := by
  have walk (n : ℕ) (t : ℤ) (atT : t = i+n) (endT : t < j) :
      f.TurnAt x v t ↔ (t-i)%2 = 1 := by
    induction n generalizing t with
    | zero =>
      rw [show t = i by omega]
      exact iff_of_false start (by omega)
    | succ n ih =>
      rw [turn_step axis (inside t (by omega) endT),ih (t-1) (by omega) (by omega)]
      omega
  have rule (t : ℤ) (lo : i ≤ t) (hi : t < j) :=
    walk (t-i).toNat t (by omega) hi
  have edge := rule (j-1) (by omega) (by omega)
  have := mt edge.mpr stop
  exact ⟨by omega,rule⟩

end Fold
end FccHP
