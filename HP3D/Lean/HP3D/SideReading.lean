module

public import HP3D.SideChecklist

/-! Read the three summaries and both side-slot tests as ordinary masks on the original matching. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Side
open Way Bond Revision Extension

open Assembly Relay Trade EvenRun Tier
open Run Terminal

namespace Table

abbrev Bits := Test → Bool
def bits (z : Scene) : Bits := fun f => f z.data z.ptr
def test (f : Bits → Bool) : Test := fun a i => f (fun t => t a i)

def src (b : Bits) : Source :=
  if b missed then
    if b (after missed) then if b firstD then .firstD else .laterD
    else if b oneNext then if b firstD then .firstW else .laterW
    else if b firstD then .firstA else .laterA
  else .off

def kind (b : Bits) : Kind :=
  if b reserved then
    if b positive then
      if b missed then
        if b firstD then if b oneNext then .firstOne else .firstLong
        else if b oneNext then .lateOne else .lateLong
      else if b Exchange.unitGap then .single else .matched
    else if b (donorMask false) then .left
    else if b (donorMask true) then .right else .neither
  else .openSlot

def dst (b : Bits) : Target :=
  ⟨kind b, if b (previous missed) then .miss else
    if b (previous reserved) then .busy else .free, b (after reserved)⟩

def grd (b : Bits) : Guard :=
  ⟨b (previous reserved),b reserved,b (after reserved),b Release.safePos,b fresh⟩

def clearMask := test fun b => !b Profile.long && !b (after missed) &&
  !(b Exchange.unitGap && b (previous missed) && b (previous (previous missed)))

def nearMask (fixed : Bool) := test fun b => !b reserved &&
  (!b (after reserved) || b (after Exchange.unitGap)) && (fixed || !b (previous reserved))
def farMask (fixed : Bool) := test fun b =>
  b clearMask && b (after clearMask) && (fixed || b (previous clearMask))

def readS (z : Scene) := src (bits z)
def readT (z : Scene) := dst (bits z)
def readG (z : Scene) := grd (bits z)

theorem test_iff (f : Bits → Bool) (z : Scene) : sees (test f) z ↔ f (bits z) = true := read_test ..
theorem at_bit (z : Scene) (f : Test) : bits z f = true ↔ sees f z := (read_test ..).symm

theorem ahead_bit : ∀ᶠ z in bulk, ∀ f, bits z (after f) = true ↔ sees f (next z) := by
  filter_upwards [next_test] with z a f
  exact (at_bit ..).trans (a f).symm

theorem prior_bit : ∀ᶠ z in bulk, ∀ f, bits z (previous f) = true ↔ sees f (p z) := by
  filter_upwards [previous_test] with z a f
  exact (at_bit ..).trans (a f).symm

structure Origin (s : Source) (z : Scene) : Prop where
  on : D z
  head : s.first = true ↔ F z
  pair : s.double = true ↔ D (next z)
  one : s.short = true ↔ S z
  firstOne : s = .firstW ↔ F₁ z
  middle : s = .laterD ↔ Mid z
  final : s.matched = true ↔ NL z

theorem origin : ∀ᶠ z in bulk, readS z ≠ .off → Origin (readS z) z := by
  filter_upwards [ahead_bit,long_partner,mid_iff,late_iff,first_iff,long_iff] with z a b c d e f
  have t : readS z = if D z then
      if D (next z) then if F z then .firstD else .laterD
      else if S z then if F z then .firstW else .laterW
      else if F z then .firstA else .laterA
    else .off := by
    simp only [readS,src,a,at_bit,D,F,S,next]
  rw [t]
  by_cases m : D z
  · rw [ite_eq_left m]
    intro _
    have l : Mid z ↔ ¬F z ∧ D (next z) := by rw [c,d,e]; simp [m,next]
    have k := F₁_iff (z:=z)
    clear c d e t a
    simp only [next] at *
    split_ifs <;> constructor <;>
      simp [Source.first,Source.short,Source.double,Source.matched, *,next]
  simp [m]

end Table

end Side
end Scene
end
end HP3D.Profile
