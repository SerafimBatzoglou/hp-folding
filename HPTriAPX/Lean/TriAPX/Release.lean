module
public import TriAPX.StripScore

/-! A released disk costs at most four strips. All other strips
are counted by the actual geometric H adjacency relation. -/
@[expose] public section
namespace TriAPX.Triples
open Finset
variable {α : Type} [Fintype α] (B : Triples (α × Bool))

def pairLabel (a : α) := B.tag (a,false)
def Paired := ∀ a, B.tag (a,true) = B.tag (a,false)

theorem full_value (same : B.Paired) : ceiling B.word = ∑ a, (8*B.pairLabel a+9) := by
  have h := B.h_count
  rw [Fintype.sum_prod_type] at h
  have e : (hs B.word).card = ∑ a, (4*B.pairLabel a+6) := by
    apply h.trans
    apply sum_congr rfl
    intro a _
    rw [Fintype.sum_bool,same a,pairLabel]
    omega
  rw [ceiling,B.starts_count,e,Fintype.card_prod,Fintype.card_bool]
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul]
  omega

theorem saturated {f : Fold B.word} (same : B.Paired)
    (full : Strips f B.pairLabel univ) :
    f.score = ceiling B.word ∧ optimum B.word = ceiling B.word := by
  have h := full.lower B.spelling.isolated
  rw [← B.full_value same] at h
  have a := f.le_optimum
  have b : optimum B.word ≤ ceiling B.word := optimum_ceiling B.spelling.isolated
  omega

variable [DecidableEq α]

theorem released {b u : ℕ} {S : Finset α} {f : Fold B.word} (same : B.Paired)
    (tags : ∀ a, B.tag a ≤ b) (kept : Strips f B.pairLabel S) (few : Sᶜ.card ≤ 4*u) :
    ceiling B.word ≤ f.score + releaseRate b * u := by
  have h := kept.lower B.spelling.isolated
  rw [B.full_value same,← sum_add_sum_compl S]
  apply Nat.add_le_add h
  calc
    _ ≤ ∑ _ ∈ Sᶜ, (8*b+12) := by
      apply sum_le_sum
      intro a _
      have := tags (a,false)
      unfold pairLabel
      omega
    _ = Sᶜ.card*(8*b+12) := by simp
    _ ≤ 4*u*(8*b+12) := Nat.mul_le_mul_right _ few
    _ = releaseRate b * u := by unfold releaseRate; ring

theorem approx_loss {b u a c : ℕ} {S : Finset α} {f witness : Fold B.word} (same : B.Paired)
    (tags : ∀ x, B.tag x ≤ b) (kept : Strips witness B.pairLabel S) (few : Sᶜ.card ≤ 4*u)
    (near : Approx f a c) :
    c*(ceiling B.word-f.score) ≤ c*(releaseRate b*u) + a*ceiling B.word := by
  have w := B.released same tags kept few
  have lo := Nat.mul_le_mul_left c w
  have hi := (Nat.mul_le_mul_left c witness.le_optimum).trans near.2
  have v := f.score_le_ceiling B.spelling.isolated
  have t := Nat.mul_le_mul_left a v
  rw [Nat.mul_add] at lo
  rw [Nat.add_mul] at hi
  rw [Nat.mul_sub]
  omega

end TriAPX.Triples
