module

public import HP3D.SixLanes

/-! Connect any ordered list of distinct rows whose actual intervening HP subwords have the required lengths. The order is witnessed by the route induction. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace Pads

open FaceRows
variable {ι : Type} [DecidableEq ι] {t : Sample} {s : ℕ}

inductive Route (F : FaceRows ι t) (a : ι → Fin s) (w : ℕ) (d : ι → Bool) :
    Finset ι → Gaps → ι → ι → Prop where
  | one (i : ι) : Route F a w d {i} (orient (d i) (F.panel i).line.word) i i
  | cons {i j k : ι} {I : Finset ι} {b : Gaps} (g : Gaps)
    (tail : Route F a w d I b j k) (new : i ∉ I)
    (near : (port F a w i (!(d i))).Close (port F a w j (d j)))
    (enough : (port F a w i (!(d i))).cost+(port F a w j (d j)).cost < Lower.span g) :
    Route F a w d (insert i I) (orient (d i) (F.panel i).line.word++g++b) i k

def lanes (F : FaceRows ι t) (a : ι → Fin s) (w : ℕ) (I : Finset ι) : Set Cell :=
  {v | ∃ i ∈ I, v ∈ lane F a w i}

def costAt (F : FaceRows ι t) (i : ι) := (F.panel i).line.cost+9

variable [Fintype ι] {F : FaceRows ι t} {a : ι → Fin s} {w n : ℕ} {f : Bool}
  {I : Finset ι} {d : ι → Bool} {b : Gaps} {i j : ι} {u : ι → ℕ}

theorem Route.chain (r : Route F a w d I b i j) (h : Prism.Fits w n f F a)
    (p : F.Walks a u) :
    ∃ k, k+9 = ∑ m ∈ I, costAt F m ∧
      Chain b (lanes F a w I) (port F a w i (d i)) (port F a w j (!(d j)))
        k (I.biUnion (base F a)) (F.pool a) (∑ m ∈ I, returnAt F u m) := by
  induction r with
  | one i =>
    refine ⟨(F.panel i).line.cost,by simp [costAt],?_⟩
    simpa [lanes] using row_chain h p i (d i)
  | @cons i j k I b g r ne near e ih =>
    obtain ⟨l,v,y⟩ := ih
    have z : Disjoint (lane F a w i) (lanes F a w I) := by
      apply Set.disjoint_left.mpr
      rintro x a ⟨m,t,g⟩
      exact Set.disjoint_left.mp (lane_apart h (show i≠m by rintro rfl; contradiction)) a g
    have c := (row_chain h p i (d i)).connect y z g near e
    have m : lanes F a w (insert i I)=lane F a w i ∪ lanes F a w I := by
      ext; simp [lanes]
    refine ⟨(F.panel i).line.cost+9+l,?_,by rw [m,biUnion_insert,sum_insert ne]; exact c⟩
    rw [sum_insert ne,costAt,← v]
    omega

end Pads
end

end Tiles

end HP3D.Profile.Runs
