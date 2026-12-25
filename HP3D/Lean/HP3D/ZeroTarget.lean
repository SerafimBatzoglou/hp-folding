module

public import HP3D.TerminalTests

/-! A last occupied zero must be owned from the left. It excludes both possible outgoing edges. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Terminal
open Run

def finalSlot := bothAt (bothAt reserved (negated positive)) (negated (after reserved))
def lastZero (z : Scene) := sees doubleD z ∧ sees finalSlot (below.go z) ∧
  sees empty (below.go (before.go (below.go z)))

theorem slot_iff : ∀ᶠ z in bulk, sees finalSlot z ↔
    M z ∧ ¬sees positive z ∧ ¬M (ahead.go z) := by
  filter_upwards [next_test] with z n
  unfold finalSlot M
  rw [signal_and,signal_and,signal_not,signal_not,n,and_assoc]

theorem owned : ∀ᶠ z in bulk, sees finalSlot z → sees (donorMask false) z := by
  filter_upwards with z h
  rw [read_test,finalSlot] at h
  simp only [bothAt,negated,after,reserved,positive,Bool.and_eq_true,Bool.not_eq_true',
    Bool.or_eq_false_iff,Scan.used,decide_eq_false_iff_not,ne_eq,not_not] at h
  rw [read_test,donorMask]
  generalize z.ptr = i at h ⊢
  have p : Scan.left z.data i = true := by
    have := h.1.1
    simp [h.1.2,h.2.2.1] at this
    exact this
  cases i with
  | zero => simp [Scan.left] at p
  | succ i =>
    obtain ⟨w,v⟩ := (Scan.left_eq ..).mp p
    have q : 2 ≤ Scan.gap z.data i := by unfold Scan.legal at w; omega
    simp [previous,Release.give,Scan.used,q,p,v,missed,Scan.miss,h.1.2]

theorem byZero : ∀ᶠ z in bulk, viaPass z ↔ donated false (below.go z) ∨
    donated true (below.go z) := by
  filter_upwards [below.via in_room,below.via (donor_rule false),below.via (donor_rule true)]
    with z r a b
  simp only [Bool.false_eq_true,ite_false,ite_true] at a b
  simp only [viaPass,a,b,r.1]

theorem zero_iff : ∀ᶠ z in bulk, lastZero z ↔
    D z ∧ D (ahead.go z) ∧ ¬M (below.go (ahead.go z)) ∧ access z := by
  filter_upwards [next_test,forward,below.via slot_iff,below.via owned,
    below.via next_safe,below.via donation,byZero,below.via next_test] with z n w g t s d b y
  rw [lastZero,doubleD,signal_and,← n,w]
  constructor
  · rintro ⟨⟨a,u⟩,k,f⟩
    exact ⟨a,u,(g.mp k).2.2,.inr (b.mpr (.inl ⟨t k,f⟩))⟩
  rintro ⟨a,u,v,q|q⟩
  · exact (v (wall_iff.mp (safe_wall (s (F_info q.1).1))).1).elim
  have k := g.mpr ⟨(wall_iff.mp (d q).1).1,(d q).2.2,v⟩
  refine ⟨⟨a,u⟩,k,?_⟩
  rcases b.mp q with m|m
  · exact m.2
  have e := m.1
  rw [read_test,donorMask] at e
  rw [M,y,read_test] at v
  simp only [ite_true,after,Release.give,Bool.and_eq_true] at e
  exact (v ((Bool.or_eq_true ..).mpr (.inr e.1.1.2))).elim

end Terminal
end Scene
end
end HP3D.Profile
