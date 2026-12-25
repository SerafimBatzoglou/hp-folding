module

public import SquareHP.SpacerMeeting

/-! A canonical straight rendering indexed by the same Kind values as
    the printed list. Only intervals with enough clearance will be used. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
open Draw
variable (P : Plan) (l : ℕ)

def timer : Times := fun r k => ∑ x ∈ Finset.range k, P.listStep l r x

abbrev axisX (k : ℕ) := P.timer l 2 k

theorem timer_next (r k : ℕ) :
    P.timer l r (k+1) = P.timer l r k + P.listStep l r k := Finset.sum_range_succ _ _

theorem timer_mono (r : ℕ) : StrictMono (P.timer l r) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [timer_next]
  have := (P.legal_listStep l r i).1
  omega

theorem timer_diff (r k : ℕ) :
    P.timer l r (k+1)-P.timer l r k = P.listStep l r k := by
  rw [timer_next,Nat.add_sub_cancel_left]

def setback (z : ℕ) (last : Bool) : ℤ := if last then 0 else 118-((z:ℤ)+1)

def stencil : Kind → Regions
  | .code j u => markShape (P.size.V j u).toNat
  | .active j last => activeShape P.rise (P.z l j) (setback (P.z l j) last)
  | .move j last => fun r => rect 0 r (P.movement l j last+1) 1
  | .link => fun r => rect 0 r (P.link l+1) 1
  | .plain => fun r => rect 0 r (118+1) 1

def tile (k : ℕ) := P.stencil l (P.size.kind l k)
def placed := liftRegions (P.timer l) (P.tile l)

theorem from_kind {k j : ℕ} {last : Bool} (h : P.size.kind l k = .active j last) :
    j < P.size.countF l ∧
    k = P.place l (if last then 33+33*j else 31+33*j) := by
  unfold Size.kind at h
  dsimp only at h
  split at h
  next e =>
    let a := (k-P.size.baseLink)/P.size.pitch l
    change kindAt (P.size.countF l) a = _ at h
    change k = P.place l a at e
    have nonneg : 0 ≤ a/33 := Nat.zero_le _
    have pos : 0 ≤ a := Nat.zero_le _
    unfold kindAt at h
    split_ifs at h
    all_goals
      cases h
      refine ⟨by omega,e.trans (congrArg (P.place l) ?_)⟩
      simp only [Bool.false_eq_true,↓reduceIte]
      omega
  contradiction

theorem active_data {j : ℕ} (H : P.Scaled) (h : Program.Block l) (b : j < P.size.countF l)
    (last : Bool) :
    118 < P.z l j ∧ setback (P.z l j) last ≤ 0 ∧
      118 ≤ setback (P.z l j) last+P.z l j+1 := by
  have := H.active_bounds h b
  unfold setback
  split <;> omega

theorem shape_ok (H : P.Scaled) (h : Program.Block l) (k : ℕ) :
    Parallel (P.listStep l 2 k) (fun r => P.listStep l r k) (P.tile l k) := by
  unfold listStep tile
  generalize e : P.size.kind l k = t
  cases t with
  | plain => exact straight_parallel 118
  | link => exact straight_parallel _
  | move j last => exact straight_parallel _
  | code j u =>
    have m := P.size.kind_ok l k
    rw [e] at m
    exact (mark_pair (P.size.legal_V (l := l) (j := j) m.1 u)).parallel
  | active j last =>
    have b := (P.from_kind l e).1
    obtain ⟨r,a,c⟩ := P.active_data l H h b last
    have even : P.z l j%2 = 0 := by unfold Plan.z Z; split_ifs <;> omega
    exact (active_pair (show 0 < P.rise by unfold rise; omega) r even a c).parallel

theorem straight_shapes (H : P.Scaled) (h : Program.Block l) :
    Horizontal (P.timer l) (P.tile l) := by
  refine ⟨fun r _ => P.timer_mono l r,fun k => ?_⟩
  simp only [P.timer_diff]
  exact P.shape_ok l H h k

end SquareHP.Rails.Size.Plan
