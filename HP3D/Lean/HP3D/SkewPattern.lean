module

public import HP3D.SkewBits

/-! Emit an alternating sequence of shortened ends on retained runs. The two phases have the same width, hole count and number of H sites. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


def live (m : ℕ) : Bool := decide (m=2 ∨ m%2=1)
def two (m : ℕ) : Bool := decide (m=2)

def middle (m : ℕ) := (m+1)/2-2

def piece (r : Bool) (m : ℕ) :=
  if r then ribbon (middle m) (live m) (two m) else ribbon (middle m) (two m) (live m)

def pattern : Bool → List ℕ → List Bool
  | _, [] => []
  | r, m::l => if nonsingle m then piece r m ++ pattern (!r) l else pattern r l

theorem shape (r : Bool) (m : ℕ) :
    (piece r m).length=middle m+2 ∧ holes (piece r m)=(live m).toNat+(two m).toNat := by
  cases r <;> simp [piece,ribbon_size,ribbon_holes,add_comm]

theorem count (r : Bool) {m : ℕ} (h : 2 ≤ m) :
    2*(piece r m).length=m+holes (piece r m) := by
  rw [(shape ..).1,(shape ..).2]
  by_cases a : m=2
  · subst m; cases r <;> decide
  by_cases d : m%2=1 <;> simp [live,two,a,d,middle] <;> omega

theorem both_eq (l : List ℕ) (r q : Bool) :
    (pattern r l).length=(pattern q l).length ∧ holes (pattern r l)=holes (pattern q l) := by
  induction l generalizing r q with
  | nil => exact ⟨rfl,rfl⟩
  | cons m l ih =>
    rw [pattern,pattern]
    split
    · rw [List.length_append,List.length_append,holes_append,holes_append,(shape ..).1,
        (shape ..).1,(shape ..).2,(shape ..).2,(ih (!r) (!q)).1,(ih (!r) (!q)).2]
      exact ⟨rfl,rfl⟩
    exact ih ..

theorem counts (l : List ℕ) (r : Bool) :
    2*(pattern r l).length =
      excess l + 2*l.countP nonsingle + holes (pattern r l) := by
  induction l generalizing r with
  | nil => simp [pattern,excess,holes]
  | cons m l ih =>
    rw [pattern,List.countP_cons,show excess (m::l) = m-2+excess l by rfl]
    split
    · rename_i g
      have d : 2 ≤ m := of_decide_eq_true g
      have := count r d
      have := ih (!r)
      rw [List.length_append,holes_append]
      omega
    rename_i g
    have d : m < 2 := by simpa [nonsingle] using g
    have := ih r
    omega

end HP3D.Profile.Runs.Skew
