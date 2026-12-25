module

public import HP3D.WideColumn

/-! Primitive columns for the 23 prices. The last lane is a common three-step increment on each tail residue. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

inductive Field where
  | one | gap | group | request | active | fourth
  | col | lost | cuts | special | short | strip
  | variableDepth (j : ℕ)
  deriving DecidableEq, Repr

def decode : ℕ → Gen
  | 0 => .gap
  | 1 => .plain
  | 2 => .streak
  | m => .run m

def z (i : Gen) : ℕ := match i with
  | .gap => 0
  | .plain => 1
  | .streak => 2
  | .run m => m

theorem decode_z {i : Gen} (h : i.Valid) : decode (z i) = i := by
  cases i with
  | run m =>
    change 3 ≤ m at h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [z,add_comm]
    rfl
  | _ => rfl

def stripGain (m : ℕ) :=
  max (max (max (84*(m-144)) (104*(m-152))) (max (114*(m-160)) (124*(m-167))))
    (max (129*(m-174)) (134*(m-190)))

def inRun (f : ℕ → ℕ) (m : ℕ) := if 3 ≤ m then f m else 0

def Field.value : Field → ℕ → ℕ
  | .one => fun m => if m < 3 then 1 else m-2
  | .gap => fun m => if m = 0 then 1 else 0
  | .group => fun m => if m = 1 ∨ m = 2 then 1 else 0
  | .request => fun m => if m = 2 then 1 else 0
  | .active => fun m => if 3 ≤ m then 1 else 0
  | .fourth => fun m => if 4 ≤ m then 1 else 0
  | .col => inRun columns
  | .lost => inRun fun m => min 3 (columns m)
  | .cuts => inRun fun m => 3*columns m-m-(if m = 3 then 1 else 0)
  | .special => fun m => if m = 3 then 1 else 0
  | .short => fun m => if m = 3 ∨ m = 4 then 1 else 0
  | .strip => stripGain
  | .variableDepth j => inRun (Depth.value (Depth.key (j%12)))

def Field.slope : Field → ℕ
  | .one => 3
  | .col => 1
  | .strip => 402
  | .variableDepth j => 3*(Depth.key (j%12)).unit
  | _ => 0

def Field.lane (f : Field) (i : ℕ) := if i = 1027 then f.slope else f.value i

theorem Field.increment (f : Field) (m : ℕ) (h : 1024 ≤ m) :
    f.value (m+3) = f.value m + f.slope := by
  cases f with
  | variableDepth j =>
    simp only [value,inRun,show 3 ≤ m+3 by omega,show 3 ≤ m by omega,ite_true,slope]
    exact Depth.increment _ m h
  | strip =>
    have a (t : ℕ) (p : 1024 ≤ t) : stripGain t = 134*(t-190) := by
      unfold stripGain
      omega
    rw [value,slope,a _ h,a _ (by omega)]
    omega
  | _ =>
    simp only [value,slope,inRun,columns]
    split_ifs <;> first | contradiction | omega

theorem depth_lane (j m : ℕ) :
    (Field.variableDepth j).lane m = Depth.sample (j%12) m := by
  simp only [Field.lane,Field.slope,Field.value,inRun,Depth.sample]
  split_ifs <;> first | rfl | omega

theorem periodic (f : ℕ → ℤ) (d : ℤ) (hd : ∀ m, 1024 ≤ m → f (m+3) = f m+d)
    (k : 0 ≤ d) (h : ∀ i < 1027, 0 ≤ f i) : ∀ i, 0 ≤ f i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases e : i < 1027
    · exact h i e
    have j : i-3 < i := by omega
    have q := hd (i-3) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at q
    rw [q]
    exact add_nonneg (ih _ j) k

end
end HP3D.Profile.Runs
