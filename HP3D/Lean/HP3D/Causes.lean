module

public import HP3D.Signals

/-! Four and only four ways to cancel a run head. The release flag still refers to its row owner. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

abbrev Event := Scene → Prop
def bypass (z : Scene) := F z ∧ T (below.go z)
def lift (z : Scene) := F z ∧ F (below.go z) ∧ sees emptyTwo (below.go (below.go z))
def donate (z : Scene) := Release.relinquished z.fits z.i.1 z.i.2
def pass (z : Scene) := F z ∧ donate (below.go z)
def fill (z : Scene) := F₁ z ∧ FL (below.go z) ∧ Y (below.go (below.go z))
def change (z : Scene) := lift z ∨ pass z ∨ fill z
def canceled (z : Scene) := Release.cancel z.fits z.i.1 z.i.2
def erased (z : Scene) := Release.lost z.fits z.i.1 z.i.2
def candidate (z : Scene) := F z ∧ B (below.go z)

theorem target_read : ∀ᶠ z in bulk, ∀ f,
    sees f (below.go z) ↔ z.s.lookup f z.a z.r (target z.i.1) z.i.2 := by
  filter_upwards [below_eq] with z h f
  simp only [sees,Move.go,h,nextZ]

theorem double_read : ∀ᶠ z in bulk, ∀ f, sees f (below.go (below.go z)) ↔
    z.s.lookup f z.a z.r (target (target z.i.1)) z.i.2 := by
  filter_upwards [below_eq,below.via target_read] with z e g f
  rw [g]
  simp only [Move.go,e,nextZ]

theorem empty_iff : ∀ᶠ z in bulk, sees emptyTwo z ↔ ¬M z ∧ ¬M (before.go z) := by
  filter_upwards [previous_test] with z h
  unfold M
  rw [h]
  simp [read_test,emptyTwo]

theorem freed : ∀ᶠ z in bulk, ¬M (before.go (below.go z)) ↔
    Released z.s z.a z.r z.i.1 (earlier z.i.1 z.i.2) := by
  filter_upwards [interior,below_eq,below.via before_eq] with z v e b
  have d := (z.s.target_ok (active_ok v)).2.2.1
  simp only [Move.go,e,nextZ,earlier,d] at b
  rw [Released,and_iff_right (before_inner v).1]
  simp only [M,sees,Move.go,e,nextZ,b.1,b.2,Bool.not_eq_true,earlier]

theorem lifted : ∀ᶠ z in bulk, canLift z.s z.a z.r z.i.1 z.i.2 ↔
    F z ∧ sees emptyTwo (below.go z) := by
  filter_upwards [interior,below.via empty_iff,freed,target_read] with z v e q t
  rw [e,q,M,t]
  simp only [Patch.canLift,eligible,active_ok v,inner_ok v,true_and,F,sees,Released,
    (inner_ok v).1,Bool.not_eq_true]
  tauto

theorem bypassed : ∀ᶠ z in bulk, canPass z.s z.a z.r z.i.1 z.i.2 ↔ bypass z := by
  filter_upwards [interior,freed,target_read,below.via previous_test] with z v q t p
  have n : T (below.go z) → ¬M (before.go (below.go z)) := by
    unfold T M
    rw [p]
    simp only [read_test,fresh,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true]
    exact And.right
  rw [q] at n
  simp only [T,t] at n
  rw [bypass,T,t]
  simp only [canPass,eligible,active_ok v,inner_ok v,true_and,F,sees]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,n h.2⟩,h.2⟩⟩

theorem causes : ∀ᶠ z in bulk, canceled z ↔ bypass z ∨ change z := by
  filter_upwards [interior,below_eq,below.via interior,bypassed,below.via lifted,
      target_read,double_read] with z v b u a l t d
  have g := active_ok u
  simp only [Move.go,b,nextZ] at g
  have q : canLift z.s z.a z.r (target z.i.1) z.i.2 ↔
      F (below.go z) ∧ sees emptyTwo (below.go (below.go z)) := by
    rw [← l]
    simp only [Move.go,b,nextZ]
  have e : donate (below.go z) ↔ Release.relinquished z.fits (target z.i.1) z.i.2 := by
    simp only [donate,Move.go,b,nextZ]
  simp only [canceled,Release.cancel,a,Release.inbound,Release.grant,Release.vacancy,
    active_ok v,inner_ok v,(inner_ok v).1,g,true_and,q,change,lift,pass,fill,e,
    FL,Y,t,d]
  rfl

end Scene
end
end HP3D.Profile
