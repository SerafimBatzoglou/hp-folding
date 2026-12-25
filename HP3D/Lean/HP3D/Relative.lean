module

public import HP3D.BulkMean

/-! Look at a fixed offset relative to a station. Both axes are
oriented according to the initial face. Crossing faces reverses
the convention used by the next move. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Lower.Patch

namespace Scene
structure Move where
  flip : Bool
  dz : ℤ
  dx : ℤ
  deriving DecidableEq

namespace Move
def index (y z : ℤ) : ℕ :=
  if color (2*z.toNat) = y then 2*z.toNat else 2*z.toNat+1

theorem index_eq {y z : ℤ} (h : valid y) (d : 0 ≤ z) :
    color (index y z) = y ∧ level (index y z) = z := by
  have := face (2*z.toNat)
  have := face_next (2*z.toNat) (by omega)
  unfold index
  unfold valid at h
  split <;> exact ⟨by omega,by unfold level; omega⟩

variable (m : Move)

def faceAt (k : ℕ) := if m.flip then 1-color k else color k
def heightAt (k : ℕ) := level k + axis (color k) m.dz
def columnAt (i : Ix) := (i.2:ℤ) + axis (color i.1) m.dx
def here (i : Ix) : Ix := (index (m.faceAt i.1) (m.heightAt i.1),(m.columnAt i).toNat)
def go (z : Scene) : Scene := {z with i := m.here z.i}
def inverse : Move := ⟨m.flip,if m.flip then m.dz else -m.dz,if m.flip then m.dx else -m.dx⟩
def radius := 2*m.dz.natAbs + m.dx.natAbs + 4
def scan (b : Bool) := if m.dz%2 = 0 then b else !b

variable {i : Ix} {z : Scene} {n : ℕ}

theorem face_valid (k : ℕ) : valid (m.faceAt k) := by
  have := face k
  unfold valid faceAt; split <;> omega

theorem info (h : inside m.radius z) :
    color (m.here z.i).1 = m.faceAt z.i.1 ∧ level (m.here z.i).1 = m.heightAt z.i.1 ∧
      ((m.here z.i).2:ℤ) = m.columnAt z.i := by
  unfold inside away radius at h
  have a : 0 ≤ m.heightAt z.i.1 := by unfold heightAt level axis; split <;> omega
  have b : 0 ≤ m.columnAt z.i := by unfold columnAt axis; split <;> omega
  have u := index_eq (m.face_valid z.i.1) a
  exact ⟨u.1,u.2,Int.toNat_of_nonneg b⟩

theorem safe (h : inside (m.radius+n) z) : inside n (m.go z) := by
  obtain ⟨_,a,b⟩ := m.info (shrink (by omega) h)
  unfold inside away radius at h
  simp only [inside,away,go]
  simp only [heightAt,level,columnAt,axis] at a b
  split_ifs at a b <;> omega

theorem tends : Tendsto m.go bulk bulk := by
  apply tendsto_def.mpr
  rintro p ⟨n,q⟩
  exact ⟨m.radius+n,fun z h => q _ (m.safe h)⟩

theorem parity (h : inside m.radius z) : odd (m.here z.i).1 = m.scan (odd z.i.1) := by
  have a := (m.info h).2.1
  unfold level heightAt axis at a
  simp only [level] at a
  unfold scan
  split_ifs at a ⊢ <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [odd,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] <;> omega

theorem cancel (h : inside (m.radius+m.inverse.radius) z) :
    m.inverse.here (m.here z.i) = z.i := by
  obtain ⟨c,e,d⟩ := m.info (shrink (by omega) h)
  obtain ⟨v,b,a⟩ := m.inverse.info (m.safe h)
  change color (m.inverse.here (m.here z.i)).1 = m.inverse.faceAt (m.here z.i).1 at v
  change level (m.inverse.here (m.here z.i)).1 = m.inverse.heightAt (m.here z.i).1 at b
  change ((m.inverse.here (m.here z.i)).2:ℤ) = m.inverse.columnAt (m.here z.i) at a
  apply Prod.ext
  · apply Slide.unique
    · rw [v,faceAt,c,faceAt,inverse]; split_ifs <;> simp
    rw [b,heightAt,c,e,heightAt,faceAt,inverse]
    have := face z.i.1
    simp only [axis]; split_ifs <;> omega
  have := face z.i.1
  apply Nat.cast_injective (R:=ℤ)
  rw [a,columnAt,c,d,columnAt,faceAt,inverse]
  simp only [axis]; split_ifs <;> omega

@[simp] theorem inv_inv : m.inverse.inverse = m := by
  cases m with
  | mk f u v => cases f <;> simp [inverse]

end Move
end Scene
end
end HP3D.Profile
