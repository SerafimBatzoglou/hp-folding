module

public import CubicHP.ClipSelect

/-! Reindex the selected blocks. Silence the last interval at a
broken join and at each track end. The first two intervals of
the second track are ordinary even if the turn needs no shift. -/
@[expose] public section
namespace CubicHP.Ratio.Arm.Clip
noncomputable section
open scoped Classical

def old (xs : Tags) (l i : ℕ) := 4*src xs l (i/4) + i%4

def broken (xs : Tags) (l j : ℕ) :=
  j+1 < 2*l ∧ src xs l j+1 < src xs l (j+1)

def silent (xs : Tags) (l i : ℕ) :=
  (i%4 = 3 ∧ (i+1 = 4*l ∨ i+1 = 8*l ∨ broken xs l (i/4))) ∨
  i = 0 ∨ i = 4*l ∨ i = 4*l+1

def remap (xs : Tags) (l i : ℕ) : Tag :=
  if silent xs l i then .quiet false else read xs (old xs l i)

def clip (xs : Tags) (l : ℕ) : Tags :=
  (List.range (8*l)).map (remap xs l)

def changeTurn (xs : Tags) (l : ℕ) := lock xs (src xs l l)

variable {xs : Tags} {l i j : ℕ}

theorem size (xs : Tags) (l : ℕ) : (clip xs l).length = 8*l := by simp [clip]

theorem at_rank (xs : Tags) (h : i < 8*l) : read (clip xs l) i = remap xs l i := by
  simp [clip,read,h]

theorem period (xs : Tags) (l i : ℕ) : old xs l i % 4 = i%4 := by unfold old; omega

theorem Safe.first (a : Safe xs l) : 0 < l := by have := a.locks; omega

theorem Safe.inside (a : Safe xs l) (h : i < 8*l) :
    old xs l i < xs.length + dummy xs := by
  have := (a.spec (by omega : i/4 < 2*l)).1
  unfold blocks at this
  unfold old
  omega

theorem Safe.increasing (a : Safe xs l) (e : i < j) (h : j < 8*l) :
    old xs l i < old xs l j := by
  unfold old
  by_cases t : i/4 = j/4
  · rw [t]; omega
  have := a.strict (show i/4 < j/4 by omega) (by omega)
  omega

theorem Safe.turn_space (a : Safe xs l) :
    old xs l (4*l-1)+4 ≤ old xs l (4*l) ∨ changeTurn xs l := by
  have p := a.first
  rcases a.middle p with g|g
  · left
    unfold old
    rw [show (4*l-1)/4 = l-1 by omega,show 4*l/4 = l by omega]
    omega
  · exact Or.inr g

theorem on (xs : Tags) (h : (read (clip xs l) i).active) :
    i < 8*l ∧ ¬silent xs l i ∧ (read xs (old xs l i)).active := by
  have u : i < 8*l := by
    by_contra! z
    rw [read_out (by rw [size]; omega : (clip xs l).length ≤ i)] at h
    contradiction
  rw [at_rank xs u,remap] at h
  split at h
  · contradiction
  exact ⟨u,by assumption,h⟩

theorem Safe.joint (a : Safe xs l) (p : 0 < i) (h : i < 8*l)
    (u : ¬silent xs l (i-1)) : old xs l (i-1) + 1 = old xs l i := by
  unfold old
  by_cases t : (i-1)/4 = i/4
  · rw [t]; omega
  have e : (i-1)/4 + 1 = i/4 := by omega
  have b : ¬broken xs l ((i-1)/4) := fun y => u (.inl ⟨by omega,.inr (.inr y)⟩)
  unfold broken at b
  rw [e] at b
  have := a.strict (show (i-1)/4 < i/4 by omega) (by omega)
  omega

theorem Safe.ordered (a : Safe xs l) : Ready 0 (clip xs l) := by
  constructor
  · intro j
    rw [Nat.zero_add]
    by_cases h : j < 8*l
    · rw [at_rank xs h,remap]
      split
      · trivial
      rw [← period xs l j]
      exact fit a.ready _
    rw [read_out (by rw [size]; omega : (clip xs l).length ≤ j)]
    trivial
  · intro j h
    obtain ⟨b,u,v⟩ := on xs h
    have p : 0 < j := by
      unfold silent at u
      omega
    refine ⟨p,?_⟩
    rw [at_rank xs (by omega : j-1 < 8*l),remap]
    split
    · rfl
    rename_i q
    have e := a.joint p b q
    rw [show old xs l (j-1) = old xs l j - 1 by omega]
    exact (a.ready.prev _ v).2
  · intro j h
    obtain ⟨b,u,v⟩ := on xs (Tag.two_active (Tag.spare_two h))
    rw [at_rank xs b,remap,ite_eq_right u] at h
    have r := Tag.rank (fit a.ready _) (Tag.spare_two h)
    rw [period] at r
    refine ⟨by omega,?_⟩
    rw [at_rank xs (by omega : j-2 < 8*l),remap]
    split
    · rfl
    have e : old xs l (j-2) = old xs l j-2 := by
      unfold old
      rw [show (j-2)/4 = j/4 by omega]
      omega
    rw [e]
    exact (a.ready.both _ h).2

theorem Safe.clipped (a : Safe xs l) : Clipped (8*l) (clip xs l) := by
  have p := a.first
  refine ⟨size _ _,by omega,a.ordered,?_,?_⟩
  · rw [at_rank xs (by omega : 8*l/2-1 < 8*l),remap,ite_eq_left (by unfold silent; omega)]
    rfl
  · rw [at_rank xs (by omega : 8*l-1 < 8*l),remap,ite_eq_left (by unfold silent; omega)]
    rfl

end
end CubicHP.Ratio.Arm.Clip
