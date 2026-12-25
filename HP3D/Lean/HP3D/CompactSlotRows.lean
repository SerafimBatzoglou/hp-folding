module

public import HP3D.CompactSlotPay

/-! Forty-two distinct slot products and a general rule for retaining signed sheet rows. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Slot

open Credits

def rows : List Row := [
  (6,[120,134,408,410]),(12,[121,136,409,411]),(6,[121,137,409,411]),
  (6,[121,138,311,409,411]),(12,[121,173,409,411]),(12,[120,147,408,412]),
  (12,[120,148,311,408,412]),(12,[120,149,311,408,412]),(12,[120,150,311,408,412]),
  (12,[121,151,409,413]),(12,[121,152,311,409,413]),(12,[121,153,311,409,413]),
  (12,[121,154,311,409,413]),(4,[120,158,408,414]),(4,[120,159,311,408,414]),
  (4,[120,160,311,408,414]),(4,[120,161,311,408,414]),(4,[121,162,409,415]),
  (4,[121,163,311,409,415]),(4,[121,164,311,409,415]),(4,[121,165,311,409,415]),
  (6,[122,124,406,420]),(12,[123,125,407,422]),(6,[123,125,407,423]),
  (6,[25,123,125,407,424]),(12,[123,125,407,459]),(12,[122,126,406,433]),
  (12,[25,122,126,406,434]),(12,[25,122,126,406,435]),(12,[25,122,126,406,436]),
  (12,[123,127,407,437]),(12,[25,123,127,407,438]),(12,[25,123,127,407,439]),
  (12,[25,123,127,407,440]),(4,[122,128,406,444]),(4,[25,122,128,406,445]),
  (4,[25,122,128,406,446]),(4,[25,122,128,406,447]),(4,[123,129,407,448]),
  (4,[25,123,129,407,449]),(4,[25,123,129,407,450]),(4,[25,123,129,407,451])]

set_option maxHeartbeats 6000000 in
theorem value (z : ℕ → ℝ) :
    sum z rows / 8 = paid z 0 286 + paid z 286 0 := by
  norm_num [sum,rows,term,paid,first,second,third,pair]
  ring

def covered (l : List Row) :=
  orderBy precedes (reference.filter fun r => l.contains r) = orderBy precedes l ∧
    (reference.all fun r => decide (0 ≤ r.1) || l.contains r) = true

theorem retain {p : ArcId → ℝ} (h : Flow p) {l : List Row} (ok : covered l) :
    sum (col p) l ≤ evaluate (col p) := by
  rw [← Merge.rearrange _ ok.1]
  suffices ∀ a : List Row, (a.all fun r => decide (0 ≤ r.1) || l.contains r) →
      sum (col p) (a.filter fun r => l.contains r) ≤ sum (col p) a from this _ ok.2
  intro a
  induction a with
  | nil => intro; exact le_rfl
  | cons r a ih =>
    intro e
    rw [List.all_cons,Bool.and_eq_true] at e
    rw [List.filter_cons]
    split
    · exact add_le_add le_rfl (ih e.2)
    rename_i absent
    have u := e.1
    rw [Bool.or_eq_true,decide_eq_true_eq] at u
    have b : 0 ≤ term (col p) r :=
      mul_nonneg (by exact_mod_cast u.resolve_right absent) (Credits.unit h _).1
    exact le_add_of_nonneg_of_le b (ih e.2)

end Slot

end
end HP3D.Profile.Compact
