module

public import CubicHP.ArmTags

/-! Simultaneous displacement. Both directions consult the original
clipped lists. Index n is the full number of markers on one list.
A track contains n/2 markers. The turn and terminal starts are
ordinary before this calculation. -/
@[expose] public section
namespace CubicHP.Ratio.Arm

structure Clipped (n : ℕ) (xs : Tags) : Prop where
  size : xs.length = n
  period : n % 8 = 0
  ready : Ready 0 xs
  turn : (read xs (n/2-1)).active = false
  terminal : (read xs (n-1)).active = false

namespace Shift

def Move (n : ℕ) (xs ys : Tags) (i : ℕ) : Prop :=
  (read xs i).spare ∧ i+3 ≤ n ∧
    (read ys (n-i-3)).active ∧ (read ys (n-i-1)).active

instance (n : ℕ) (xs ys : Tags) (i : ℕ) : Decidable (Move n xs ys i) := by
  unfold Move; infer_instance

def lane (n : ℕ) (xs ys : Tags) (i : ℕ) := if Move n xs ys i then i-1 else i

def Hit (n : ℕ) (xs ys : Tags) (i j : ℕ) : Prop :=
  (read xs i).two ∧ (read ys j).active ∧
  n ≤ i+j+3 ∧ i+j+1 ≤ n ∧ (Move n xs ys i → i+j+1 = n)

instance (n : ℕ) (xs ys : Tags) (i j : ℕ) : Decidable (Hit n xs ys i j) := by
  unfold Hit; infer_instance

def dropAt (n : ℕ) (xs ys : Tags) (j : ℕ) := ∃ i ∈ Finset.range n, Hit n xs ys i j

instance (n : ℕ) (xs ys : Tags) (j : ℕ) : Decidable (dropAt n xs ys j) := by
  unfold dropAt; infer_instance

/-- The tag at i on xs after simultaneous removals. -/
def keep (n : ℕ) (xs ys : Tags) (i : ℕ) : Tag :=
  if dropAt n ys xs i then .quiet false else read xs i

variable {n i j k : ℕ} {xs ys : Tags}

theorem alive (h : (keep n xs ys i).active) :
    (read xs i).active ∧ ¬dropAt n ys xs i ∧ keep n xs ys i = read xs i := by
  unfold keep at *
  split at h
  · contradiction
  · rename_i a
    exact ⟨h,a,ite_eq_right a⟩

theorem bounded (a : Clipped n xs) (h : (read xs i).active) :
    1 ≤ i ∧ i+1 < n ∧ i+1 ≠ n/2 := by
  have := (a.ready.prev _ h).1
  have u : i < n := by
    by_contra! e
    rw [read_out (a.size.trans_le e)] at h
    contradiction
  have ne : i ≠ n-1 := by
    rintro rfl
    rw [a.terminal] at h
    contradiction
  have nt : i ≠ n/2-1 := by
    rintro rfl
    rw [a.turn] at h
    contradiction
  omega

theorem rank (a : Clipped n xs) (h : (read xs i).two) : i%4 = 2 := by
  simpa using Tag.rank (a.ready.fits i) h

theorem neighbor (a : Clipped n xs) (p : (read xs i).active) (q : (read xs j).active) :
    i = j ∨ i+2 ≤ j ∨ j+2 ≤ i := by
  have t {u v : ℕ} (x : (read xs u).active) (y : (read xs v).active) : u+1 ≠ v := by
    intro h
    subst v
    have f := (a.ready.prev _ y).2
    rw [Nat.add_sub_cancel,x] at f
    contradiction
  have := t p q
  have := t q p
  omega

theorem lane_range (a : Clipped n xs) (ys : Tags) (h : (read xs i).active) :
    lane n xs ys i ≤ i ∧ i ≤ lane n xs ys i + 1 ∧
    (lane n xs ys i < n/2 ↔ i < n/2) ∧ (Move n xs ys i → 2 ≤ i % (n/2)) := by
  have := bounded a h
  have := a.period
  unfold lane
  by_cases m : Move n xs ys i
  · have := rank a (Tag.spare_two m.1)
    rw [ite_eq_left m]
    refine ⟨by omega,by omega,by omega,fun _ => ?_⟩
    by_cases l : i < n/2
    · rw [Nat.mod_eq_of_lt l]; omega
    rw [Nat.mod_eq_sub_mod (by omega : n/2 ≤ i),Nat.mod_eq_of_lt (by omega : i-n/2 < n/2)]
    omega
  · rw [ite_eq_right m]
    exact ⟨le_rfl,by omega,Iff.rfl,fun e => (m e).elim⟩

theorem same (a : Clipped n xs) (p : (keep n xs ys i).active)
    (q : (keep n xs ys j).active) (h : i < j) :
    lane n xs ys i + 2 ≤ lane n xs ys j := by
  have x := (alive p).1
  have y := (alive q).1
  have := (lane_range a ys x).1
  have := neighbor a x y
  by_cases m : Move n xs ys j
  · have z := (a.ready.both _ m.1).2
    have ne : i ≠ j-2 := by
      intro eq
      rw [← eq,x] at z
      contradiction
    rw [show lane n xs ys j = j-1 by exact ite_eq_left m]
    omega
  rw [show lane n xs ys j = j by exact ite_eq_right m]
  omega

theorem far_rank (a : Clipped n xs) (h : Hit n xs ys i j) : j%4 ≠ 2 := by
  have := rank a h.1
  have := a.period
  have := h.2.2
  omega

theorem intact (a : Clipped n xs) (b : Clipped n ys) (p : (read xs i).two) :
    keep n xs ys i = read xs i := by
  unfold keep
  apply ite_eq_right
  rintro ⟨_,_,h⟩
  exact far_rank b h (rank a p)

theorem displaced (a : Clipped n xs) (b : Clipped n ys) (m : Move n xs ys i) :
    (keep n xs ys i).two ∧ (keep n xs ys (i-1)).active = false ∧
      (keep n xs ys (i-2)).active = false := by
  have h := Tag.spare_two m.1
  rw [intact a b h]
  have u := (a.ready.prev _ (Tag.two_active h)).2
  have v := (a.ready.both _ m.1).2
  refine ⟨h,?_,?_⟩ <;> unfold keep <;> split <;> first | rfl | assumption

/-- Opposite starts moved simultaneously cannot approach a second
double. In the sole close congruence class the odd hit would already
be adjacent to that double. -/
theorem doubles (a : Clipped n xs) (b : Clipped n ys)
    (p : (read xs i).two) (q : (read ys j).two) :
    lane n xs ys i + lane n ys xs j + 3 < n ∨ n < lane n xs ys i + lane n ys xs j + 1 := by
  have := rank a p
  have := rank b q
  have := a.period
  have := lane_range a ys (Tag.two_active p)
  have := lane_range b xs (Tag.two_active q)
  by_contra! bad
  have eq : i+j = n := by omega
  have u : ¬Move n xs ys i := by
    intro m
    have := neighbor b m.2.2.2 (Tag.two_active q)
    omega
  have v : ¬Move n ys xs j := by
    intro m
    have := neighbor a m.2.2.2 (Tag.two_active p)
    omega
  rw [lane,lane,ite_eq_right u,ite_eq_right v] at bad
  omega

theorem opposite (a : Clipped n xs) (b : Clipped n ys)
    (p : (keep n xs ys i).two) (q : (keep n ys xs j).active) :
    lane n xs ys i + lane n ys xs j + 3 < n ∨ n < lane n xs ys i + lane n ys xs j + 1 := by
  rw [(alive (Tag.two_active p)).2.2] at p
  by_cases h : (read ys j).two
  · exact doubles a b p h
  have f : ¬ Move n ys xs j := fun z => h (Tag.spare_two z.1)
  rw [show lane n ys xs j = j by exact ite_eq_right f]
  obtain ⟨v,u,_⟩ := alive q
  have := bounded a (Tag.two_active p)
  by_contra! bad
  apply u
  refine ⟨i,Finset.mem_range.mpr (by omega),p,v,?_⟩
  unfold lane at bad
  split at bad
  · rename_i m
    have := neighbor b m.2.2.2 v
    omega
  · exact ⟨by omega,by omega,fun h => by contradiction⟩

end Shift
end CubicHP.Ratio.Arm
