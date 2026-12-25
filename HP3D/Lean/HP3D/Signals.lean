module

public import HP3D.Directions

/-! Basic implications between single-row masks for forced repairs. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

def data (z : Scene) := ambient z.a z.i.1
def ptr (z : Scene) :=
  let j := z.s.read z.r z.i.1 z.i.2
  if odd z.i.1 then z.a.length-1-j else j

theorem read_test (z : Scene) (f : Test) : sees f z ↔ f z.data z.ptr := by
  simp only [sees,lookup,oriented,ptr,data,ambient]
  split <;> rfl

theorem signal_and (f g : Test) (z : Scene) :
    sees (bothAt f g) z ↔ sees f z ∧ sees g z := by
  simp only [sees,lookup_both,Bool.and_eq_true]

def negated (f : Test) : Test := fun a i => !(f a i)

theorem signal_not (f : Test) (z : Scene) : sees (negated f) z ↔ ¬sees f z := by
  simp [read_test,negated]

theorem next_test : ∀ᶠ z in bulk, ∀ f, sees f (ahead.go z) ↔ sees (after f) z := by
  filter_upwards [interior,ahead_eq] with z d e f
  simp only [sees,Move.go,e.1,e.2,after_eq z.fits (index_ok d).1 (inner_ok d)]

def wall : Test := bothAt reserved (negated fresh)
def emptyTwo : Test := fun a i => !reserved a i && !reserved a (i-1)

abbrev F := sees firstD
abbrev D := sees missed
abbrev M := sees reserved
abbrev T := sees fresh
abbrev Y := sees Release.safePos
abbrev S := sees oneNext
abbrev F₁ := sees (lead true)
abbrev FL := sees Release.longStart
abbrev B := sees wall

variable {z : Scene}

theorem wall_iff : B z ↔ M z ∧ ¬T z := by rw [B,wall,signal_and,signal_not]

theorem F_info (h : F z) : D z ∧ B z ∧ sees positive z := by
  obtain ⟨a,b,c⟩ := Release.start_info h
  exact ⟨(read_test ..).mpr ((Bool.and_eq_true ..).mp
    ((read_test z firstD).mp h)).1,wall_iff.mpr ⟨b,fun w => Bool.noConfusion (c.symm.trans w)⟩,a⟩

theorem F₁_iff : F₁ z ↔ F z ∧ S z := signal_and ..
theorem FL_info (h : FL z) : F z ∧ ¬S z := by
  refine ⟨(signal_and ..).mp h |>.1,?_⟩
  have u := (read_test ..).mp ((signal_and ..).mp h).2
  change decide (2 ≤ Scan.gap z.data (z.ptr+1)) = true at u
  rw [decide_eq_true_eq] at u
  rw [S,read_test,oneNext,decide_eq_true_eq]; omega

theorem safe_iff : Y z ↔ sees positive z ∧ ¬F z ∧ ¬T z := by
  simp [Y,F,T,read_test,Release.safePos,and_assoc]

theorem safe_wall (v : Y z) : B z :=
  wall_iff.mpr ⟨(Release.safe_info v).2.1,(safe_iff.mp v).2.2⟩

theorem next_positive {a : Gaps} {i : ℕ} (v : missed a i) : Scan.gap a (i+1) ≠ 0 := by
  simp only [missed,Scan.miss,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    Scan.used,Bool.or_eq_false_iff] at v
  intro e
  exact Bool.noConfusion (v.2.2.symm.trans
    ((Scan.left_eq ..).mpr ⟨.inr ⟨v.1,e⟩,v.2.1⟩))

theorem next_safe : ∀ᶠ z in bulk, D z → Y (ahead.go z) := by
  filter_upwards [next_test] with z t v
  have e := (read_test z missed).mp v
  have k := next_positive e
  have l : reserved z.data z.ptr = true := by
    have r := of_decide_eq_true ((Bool.and_eq_true ..).mp e).1
    simp [reserved,positive,show Scan.gap z.data z.ptr ≠ 0 by omega]
  rw [Y,t,read_test]
  simp [after,Release.safePos,firstD,positive,k,e,fresh,l]

theorem previous_test : ∀ᶠ z in bulk, ∀ f, sees f (before.go z) ↔
    sees (fun a i => f a (i-1)) z := by
  filter_upwards [before.via next_test,before.undo] with z v d f
  change ahead.go (before.go z) = z at d
  have e := v (fun a i => f a (i-1))
  rw [d] at e
  rw [show after (fun a i => f a (i-1)) = f by funext a i; simp [after]] at e
  exact e.symm

theorem first_iff : ∀ᶠ z in bulk, F z ↔ D z ∧ ¬D (before.go z) := by
  filter_upwards [previous_test] with z v
  unfold F D
  rw [v]
  simp [read_test,firstD]

end Scene
end
end HP3D.Profile
