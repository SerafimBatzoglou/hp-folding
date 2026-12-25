module

public import HP3D.TwoOwners

/-! Two independent row tests describe donation. A third row supplies the request. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

def previous (f : Test) : Test := fun a i => f a (i-1)
def empty : Test := negated reserved
def donorMask (b : Bool) : Test :=
  if b then after (Release.give true) else previous (Release.give false)
def atOwner (b : Bool) : Move := if b then ahead else before

def donated (b : Bool) (z : Scene) :=
  sees (donorMask b) z ∧ sees empty (below.go ((atOwner b).go z))
def hand (b : Bool) (z : Scene) := F z ∧ donated b (below.go z)

theorem in_room : ∀ᶠ z in bulk, (donate z ↔
    Release.transfers z.s z.a z.r z.i.1 false (earlier z.i.1 z.i.2) ∨
    Release.transfers z.s z.a z.r z.i.1 true (later z.i.1 z.i.2)) ∧
    (Release.transfers z.s z.a z.r z.i.1 false (earlier z.i.1 z.i.2) →
      ¬Release.transfers z.s z.a z.r z.i.1 true (later z.i.1 z.i.2)) := by
  filter_upwards [far 7,interior] with z h v
  have k := (index_ok v).1
  have e := face z.i.1
  unfold inside away at h
  have t : z.s.inner z.i.1 (earlier z.i.1 (earlier z.i.1 z.i.2)) := by
    unfold inner earlier later band side; omega
  have u : z.s.inner z.i.1 (later z.i.1 (later z.i.1 z.i.2)) := by
    unfold inner later band side; omega
  obtain ⟨i,l,b,p⟩ := Release.space k t u
  exact Release.two_owners z.fits k (active_ok v) l b p (before_inner v).1 (inner_ok v).2

theorem donor_spot (b : Bool) : ∀ᶠ z in bulk, sees (donorMask b) z ↔
    sees (Release.give b) ((atOwner b).go z) := by
  filter_upwards [previous_test,next_test] with z p n
  cases b
  · exact (p (Release.give false)).symm
  exact (n (Release.give true)).symm

theorem donor_rule (b : Bool) : ∀ᶠ z in bulk, donated b z ↔
    Release.transfers z.s z.a z.r z.i.1 b
      (if b then later z.i.1 z.i.2 else earlier z.i.1 z.i.2) := by
  filter_upwards [donor_spot b,(atOwner b).via target_read,before_eq,ahead_eq]
    with z d t p n
  rw [donated,d,empty,signal_not,t]
  cases b <;> simp only [atOwner,Bool.false_eq_true,ite_false,ite_true,Move.go,sees,
    Release.transfers,p.1,p.2,n.1,n.2,Bool.not_eq_true]

theorem hands : ∀ᶠ z in bulk,
    (pass z ↔ hand false z ∨ hand true z) ∧ (hand false z → ¬hand true z) := by
  filter_upwards [below.via in_room,below.via (donor_rule false),below.via (donor_rule true)]
    with z r a b
  simp only [Bool.false_eq_true,ite_false,ite_true] at a b
  simp only [pass,hand,r.1,a,b,and_or_left]
  exact ⟨trivial,fun m n => r.2 m.2 n.2⟩

end Scene
end
end HP3D.Profile
