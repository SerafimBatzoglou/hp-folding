module

public import HP3D.License

/-! A concrete simultaneous policy. Lift each eligible request even if
its home column will not be needed. This avoids a dependency
on the instruction in the preceding row. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode

variable (s : Slide) (a : Gaps) (r k : ℕ) (x : ℤ)

def eligible :=
  s.active k ∧ s.inner k x ∧ s.lookup firstD a r k x ∧
    Released s a r k (earlier k x)

def canLift := eligible s a r k x ∧ Released s a r k x
def canPass := eligible s a r k x ∧ s.lookup fresh a r (target k) x

def receives :=
  s.active k ∧ s.band x ∧
    (s.lookup Profile.reserved a r (target k) x = false ∨
      (s.lookup firstD a r k x ∧ canLift s a r (target k) x))

def instructions : Mode :=
  if canLift s a r k x then lifted else
  if canPass s a r k x then over else
  if receives s a r k x then Mode.cross else stay

theorem lifted_iff : instructions s a r k x = lifted ↔ canLift s a r k x := by
  unfold instructions
  split_ifs <;> simp_all

theorem over_iff : instructions s a r k x = over ↔ canPass s a r k x := by
  have f : canPass s a r k x → ¬canLift s a r k x := by
    rintro ⟨_,e⟩ ⟨_,_,b⟩
    unfold lookup Profile.oriented at e b
    have g (a : Gaps) (i : ℕ) (q : fresh a i) (u : Profile.reserved a i = false) : False := by
      simp only [fresh,Bool.and_eq_true,decide_eq_true_eq] at q
      simp [Profile.reserved,Profile.positive,q.1] at u
    by_cases w : odd (target k) = true <;>
      simp only [w,ite_true,Bool.false_eq_true,ite_false,Profile.opposite] at e b <;>
      exact g _ _ e b
  unfold instructions
  split_ifs <;> simp_all

theorem cross_iff : instructions s a r k x = Mode.cross ↔
    ¬canLift s a r k x ∧ ¬canPass s a r k x ∧ receives s a r k x := by
  unfold instructions
  split_ifs <;> simp_all

theorem authorized : License s a r (instructions s a r) := by
  constructor
  · intro k x v
    rw [over_iff,lifted_iff] at v
    have q : eligible s a r k x := v.elim And.left And.left
    exact ⟨q.2.1.1,q.2.2.1⟩
  · intro k x v
    cases d : instructions s a r k x with
    | stay => contradiction
    | cross => exact ((cross_iff ..).mp d).2.2.1
    | over => exact ((over_iff ..).mp d).1.1
    | lifted => exact ((lifted_iff ..).mp d).1.1
  · intro k x v
    obtain ⟨_,_,_,g,d⟩ := (cross_iff ..).mp v
    refine ⟨g,fun _ => ?_⟩
    rcases d with b|⟨_,q⟩
    · exact .inl b
    exact .inr (.inr ⟨q.1.2.1,q.1.2.2.1,(lifted_iff ..).mpr q⟩)
  · intro k x v
    obtain ⟨g,b⟩ := (over_iff ..).mp v
    exact ⟨b,g.2.2.2⟩
  intro k x v
  obtain ⟨g,b⟩ := (lifted_iff ..).mp v
  exact ⟨b,g.2.2.2⟩

def sheetJobs (h : r+s.len ≤ a.length) (k : ℕ) := (line h (instructions s a r) k).job

theorem valid_sheet (h : r+s.len ≤ a.length) : Legal s a r (sheetJobs s a r h) :=
  ((authorized s a r).board h).legal h

theorem lift_earnings (h : r+s.len ≤ a.length) :
    ∃ B, credit (Profile.segment a r s.len) B ≤ 10*gain 6 (Profile.segment a r s.len) + 176280 ∧
      ∀ k ≤ s.last, ∀ i ≤ s.size k,
        Job.report (color k) (pathAt s k i) (sheetJobs s a r h k i) ⊆ B :=
  (valid_sheet s a r h).earns h

end
end HP3D.Lower.Patch
