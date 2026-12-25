module

public import HP3D.SideReading

/-! The target state records reserved neighbors, the actual single status and the two possible directions of donation. -/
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

theorem donor_sides (z : Scene) : sees (donorMask false) z → ¬sees (donorMask true) z := by
  simp only [read_test,donorMask,Bool.false_eq_true,ite_false,ite_true,
    previous,after,Release.give,Bool.and_eq_true,decide_eq_true_eq,Scan.used,Bool.or_eq_true]
  generalize z.ptr = i
  intro a b
  have e := (Scan.left_eq ..).mp b.1.2
  have v := a.1.1.2
  rw [a.1.2] at v
  cases i with
  | zero => rw [show 0-1 = (0:ℕ) by decide] at a; unfold Scan.legal at e; omega
  | succ i => simp [e.2] at v

theorem decode_target : ∀ᶠ z in bulk, readT z =
    ⟨if M z then
      if sees positive z then
        if D z then
          if F z then if S z then .firstOne else .firstLong
          else if S z then .lateOne else .lateLong
        else if Exchange.Single z then .single else .matched
      else if sees (donorMask false) z then .left
      else if sees (donorMask true) z then .right else .neither
    else .openSlot,
    if D (p z) then .miss else if M (p z) then .busy else .free,
    decide (M (next z))⟩ := by
  filter_upwards [prior_bit,ahead_bit] with z a b
  simp only [readT,dst,kind,a,at_bit,D,M,F,S,Exchange.Single]
  congr 1
  exact Bool.eq_iff_iff.mpr ((b reserved).trans (iff_of_eq decide_eq_true_eq).symm)

structure Destination (t : Target) (z : Scene) : Prop where
  active : t.active = true ↔ M z
  previous : t.before = true ↔ M (p z)
  prior : t.prior = true ↔ D (p z)
  post : t.follows = true ↔ M (next z)
  unit : Exchange.Single z → t.single
  fresh : T z → t.fresh
  first : F z → t.initial
  short : F₁ z → t.kind = .firstOne
  long : FL z → t.kind = .firstLong
  late : Late z → S z → t.kind = .lateOne
  left : donate z → sees (donorMask false) z → t.kind = .left
  right : donate z → sees (donorMask true) z → t.kind = .right

theorem positive_of_D {z : Scene} (h : D z) : sees positive z := by
  rw [D,read_test,missed,Scan.miss,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [read_test,positive,decide_eq_true_eq]
  omega

theorem destination : ∀ᶠ z in bulk, Destination (readT z) z := by
  filter_upwards [decode_target,donation,late_iff,late_no_head,next_safe,Bypass.head]
    with z e d a b n y
  have k (u : D z) : (readT z).kind =
      if F z then if S z then .firstOne else .firstLong
      else if S z then .lateOne else .lateLong := by
    rw [e]; simp only [Run.reserve u,positive_of_D u,u,ite_true]
  have l (u : Exchange.Single z) : (readT z).kind = .single := by
    obtain ⟨g,m,v⟩ := Exchange.single_info u
    simp [e,g,m,v,u]
  have w : (readT z).before = true ↔ M (p z) := by
    by_cases u : D (p z)
    · simp [e,Target.before,u,Run.reserve u]
    by_cases r : M (p z) <;> simp [e,Target.before,u,r]
  constructor
  · by_cases u : M z
    · rw [Target.active,e]
      simp only [u,ite_true]
      split_ifs <;> decide
    simp [Target.active,e,u]
  · exact w
  · by_cases u : D (p z) <;> by_cases r : M (p z) <;> simp [e,Target.prior,u,r]
  · have f : (readT z).post = true ↔ M (next z) := by rw [e]; exact iff_of_eq decide_eq_true_eq
    rw [Target.follows,Bool.or_eq_true,f]
    refine or_iff_right_of_imp ?_
    intro u
    suffices D z from (wall_iff.mp (safe_wall (n this))).1
    by_contra j
    unfold Target.initial Target.late at u
    rw [e] at u
    simp only [j,ite_false] at u
    split_ifs at u <;> simp at u
  · exact fun u => by simp [Target.single,l u]
  · intro u
    obtain ⟨m,v⟩ := y.mp u
    simp only [Target.fresh,Target.single,l m,Bool.and_eq_true,deny,w,v]; decide
  · intro u
    rw [Target.initial,k (F_info u).1,ite_eq_left u]
    split <;> decide
  · intro u
    obtain ⟨m,v⟩ := F₁_iff.mp u
    rw [k (F_info m).1,ite_eq_left m,ite_eq_left v]
  · intro u
    obtain ⟨m,v⟩ := FL_info u
    rw [k (F_info m).1,ite_eq_left m,ite_eq_right v]
  · intro u g
    rw [k (a.mp u).1,ite_eq_right (b u),ite_eq_left g]
  · intro u g
    simp [e,(wall_iff.mp (d u).1).1,(d u).2.2,g]
  intro u g
  have f : ¬sees (donorMask false) z := fun r => donor_sides z r g
  simp [e,(wall_iff.mp (d u).1).1,(d u).2.2,g,f]

end Table

end Side
end Scene
end
end HP3D.Profile
