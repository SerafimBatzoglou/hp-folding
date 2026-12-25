module
public import TriAPX.ForcedUnit

/-! Disjoint local palettes after the frame and two wall alphabets.
The four physical strip labels at one occurrence form one consecutive group. -/
@[expose] public section
namespace TriAPX

/-- An optional refinement of a physical list. The default preserves
all original labels, and a nontrivial refinement indexes logical levels. -/
structure DiskPalette where
  extra : ℕ
  paint : ℕ → Fin (extra+1)

def DiskPalette.plain : DiskPalette := ⟨0,fun _ => 0⟩

structure DiskLabels where
  wall : ℕ
  levels : ℕ
  period : ℕ
  pos : 0 < period
  palette : DiskPalette

namespace DiskLabels
variable (D : DiskLabels)

def base := 88+2*D.wall
def bound := D.base+4*D.period*D.levels*(D.palette.extra+1)
def spacing : ℤ := 100*(2*(D.bound : ℤ)+100)
def group (h : Fin D.levels) (i : ℕ) := h.val*D.period + i%D.period
def color (h : Fin D.levels) (i : ℕ) :=
  D.group h i*(D.palette.extra+1)+(D.palette.paint i).val
def label (h : Fin D.levels) (i : ℕ) (a : Fin (4*1)) := D.base+4*D.color h i+a.val+1

theorem group_bound (h : Fin D.levels) (i : ℕ) :
    D.group h i < D.levels*D.period := by
  have u := Nat.mul_le_mul_right D.period h.isLt
  rw [Nat.succ_mul] at u
  have := Nat.mod_lt i D.pos
  unfold group
  omega

theorem limits (h : Fin D.levels) (i : ℕ) (a : Fin (4*1)) :
    D.base < D.label h i a ∧ D.label h i a ≤ D.bound := by
  have u := Nat.mul_le_mul_right (D.palette.extra+1) (D.group_bound h i)
  rw [Nat.succ_mul] at u
  have t := (D.palette.paint i).isLt
  rw [bound,mul_assoc 4,mul_comm D.period D.levels,mul_assoc 4]
  unfold label color
  omega

theorem splitColor {h k : Fin D.levels} {i j : ℕ} {a b : Fin (4*1)}
    (eq : D.label h i a = D.label k j b) :
    D.group h i = D.group k j ∧ D.palette.paint i = D.palette.paint j ∧ a = b := by
  unfold label at eq
  have u := (D.palette.paint i).isLt
  have v := (D.palette.paint j).isLt
  have g : D.color h i = D.color k j := by omega
  have same : D.group h i = D.group k j := by
    unfold color at g
    rcases lt_trichotomy (D.group h i) (D.group k j) with l|l|l
    · have t := Nat.mul_le_mul_right (D.palette.extra+1) l
      rw [Nat.succ_mul] at t
      omega
    · exact l
    have t := Nat.mul_le_mul_right (D.palette.extra+1) l
    rw [Nat.succ_mul] at t
    omega
  refine ⟨same,?_,Fin.ext (by omega)⟩
  unfold color at g
  rw [same] at g
  exact Fin.ext (Nat.add_left_cancel g)

theorem collision {h k : Fin D.levels} {i j : ℕ} {a b : Fin (4*1)}
    (eq : D.label h i a = D.label k j b) :
    h = k ∧ i%D.period = j%D.period ∧ a = b := by
  obtain ⟨g,_,e⟩ := D.splitColor eq
  have u := Nat.mod_lt i D.pos
  have v := Nat.mod_lt j D.pos
  have id : h = k := by
    unfold group at g
    rcases lt_trichotomy h.val k.val with l|l|l
    · have t := Nat.mul_le_mul_right D.period l
      rw [Nat.succ_mul] at t
      omega
    · exact Fin.ext l
    have t := Nat.mul_le_mul_right D.period l
    rw [Nat.succ_mul] at t
    omega
  subst k
  exact ⟨rfl,Nat.add_left_cancel g,e⟩

theorem multiple {i j : ℕ} (lt : i < j) (eq : i%D.period = j%D.period) :
    ∃ k, j = i+k*D.period := by
  have t := Nat.mod_add_div i D.period
  have u := Nat.mod_add_div j D.period
  have v : i/D.period ≤ j/D.period := Nat.div_le_div_right lt.le
  refine ⟨j/D.period-i/D.period,?_⟩
  rw [Nat.mul_comm _ D.period,Nat.mul_sub]
  omega

def rack (h : Fin D.levels) (i : ℕ) : Slots.Rack 1 D.spacing where
  pos := by unfold spacing; omega
  mount r g := ⟨D.label h i ⟨r,g⟩,g,by have := D.limits h i ⟨r,g⟩; omega,
    by have := D.limits h i ⟨r,g⟩; unfold spacing; omega⟩

theorem tag (h : Fin D.levels) (i : ℕ) (a : Fin (4*1)) :
    (D.rack h i).markSize a = D.label h i a := Int.toNat_natCast _

theorem distinct (h : Fin D.levels) (i : ℕ) :
    Function.Injective (D.rack h i).markSize := by
  intro a b e
  rw [D.tag,D.tag] at e
  exact (D.collision e).2.2

end DiskLabels
end TriAPX
