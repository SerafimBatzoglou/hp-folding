module

public import HP3D.History

/-! The run and group counts in SHEET_BASIS and CORE_BAND.
A one-bit state pays for a transition from a longer zero run
to a singleton zero run. -/
@[expose] public section
namespace HP3D.Profile.History
open Finset
noncomputable section

def two (e : Edge) := pos e 3 && !pos e 4 && begins e
def longer (e : Edge) := !pos e 3 && !pos e 4 && begins e
def triple (e : Edge) := pos e 4 && pos e 5 && pos e 6
def quadruple (e : Edge) := pos e 3 && triple e
def isolated (e : Edge) := pos e 2 && pos e 3 && !pos e 4 && pos e 5 && pos e 6
def fourth (e : Edge) := pos e 2 && pos e 3 && pos e 4 && pos e 5 && !pos e 6

def one (x : Bool) : ℝ := if x then 1 else 0
theorem split (e : Edge) : one (begins e) = one (singleton e) + one (two e) + one (longer e) := by
  unfold singleton two longer one
  cases begins e <;> cases pos e 3 <;> cases pos e 4 <;> simp

theorem changes (e : Edge) :
    one (streak e) + (one (update e) - one e.val.2) ≤ one (begins e) - one (singleton e) := by
  unfold streak singleton update one
  cases begins e <;> cases pos e 4 <;> cases e.val.2 <;> norm_num

variable (L : Limit)

theorem nonneg (f : Edge → Bool) : 0 ≤ freq L f :=
  (represents L f) ▸ (L.rate_bounds _).1

theorem sum_freq (f : Edge → Bool) :
    freq L f = ∑ e, graph.flow L e * one (f e) := rfl

theorem groups_split :
    L.rate start = freq L singleton + freq L two + freq L longer := by
  rw [(common L).2.1,sum_freq,sum_freq,sum_freq,sum_freq,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun e _ => by rw [← mul_add,← mul_add,split]

theorem first : freq L streak ≤ freq L singleton := by
  rw [sum_freq,sum_freq]
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ ((law L).nonneg e)
  unfold streak one
  cases e.val.2 <;> cases singleton e <;> norm_num

theorem second : freq L streak ≤ L.rate start - freq L singleton := by
  have bal : ∑ e, graph.flow L e * (one (update e) - one e.val.2) = 0 :=
    (law L).balance (fun j => one j.2)
  rw [(common L).2.1,sum_freq,sum_freq,sum_freq,← sum_sub_distrib]
  apply le_trans (b:= (∑ e, graph.flow L e * one (streak e)) +
    (∑ e, graph.flow L e * (one (update e) - one e.val.2))) (by rw [bal,add_zero])
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [← mul_add,← mul_sub]
  exact mul_le_mul_of_nonneg_left (changes e) ((law L).nonneg e)

end
end HP3D.Profile.History
