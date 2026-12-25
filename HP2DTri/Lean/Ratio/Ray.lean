module
public import Ratio.Turn
public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.Group.Prod

/-! Arbitrarily long routes live in unions of lattice rays. -/
@[expose] public section
namespace Ratio

def Ray (a d x : Site) := ∃ n : ℕ, x = a + n • d

theorem Ray.here (a d : Site) : Ray a d a := ⟨0,by simp⟩

theorem Ray.back {a d x : Site} (m : Ray (a+d) d x) : Ray a d x := by
  obtain ⟨n,rfl⟩ := m
  exact ⟨n+1,by rw [succ_nsmul]; abel⟩

theorem Adj.shift {a b : Site} (h : Adj a b) (d : Site) : Adj (a+d) (b+d) := by
  simpa only [Adj, add_sub_add_right_eq_sub] using h

theorem forward {d : Site} (hd : d ∈ dirs) (x : Site) : Adj x (x+d) := by
  simpa only [Adj,add_sub_cancel_left] using hd

theorem ahead_not_near {a b d : Site} (hd : d ∈ dirs) (h : a = b ∨ Adj a b)
    (off : a+d ≠ b) : ¬ Ray (a+d) d b := by
  rintro ⟨n,eq⟩
  cases n with
  | zero => simp at eq; exact off eq.symm
  | succ n =>
    have v : b-a = d + (n+1) • d := by rw [eq]; abel
    have small : -1 ≤ (b-a).1 ∧ (b-a).1 ≤ 1 ∧ -1 ≤ (b-a).2 ∧ (b-a).2 ≤ 1 := by
      rcases h with rfl|h
      · simp
      exact (show ∀ u ∈ dirs, -1 ≤ u.1 ∧ u.1 ≤ 1 ∧ -1 ≤ u.2 ∧ u.2 ≤ 1
        by decide +kernel) _ h
    rw [v] at small
    simp only [dirs,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp at small <;> omega

structure Across (a b d : Site) : Prop where
  adj : Adj a b
  dir : d ∈ dirs
  ab : a+d ≠ b
  ba : b+d ≠ a

namespace Across
variable {a b d : Site}

theorem next (h : Across a b d) : Across (a+d) (b+d) d :=
  ⟨h.adj.shift d,h.dir,fun e => h.ab (add_right_cancel e),
    fun e => h.ba (add_right_cancel e)⟩

theorem bridge (h : Across a b d) : Adj (a+d) b ∨ Adj a (b+d) := by
  have tab : ∀ u ∈ dirs, ∀ v ∈ dirs, u ≠ v → u ≠ -v → u-v ∈ dirs ∨ u+v ∈ dirs :=
    by decide +kernel
  have u : b-a ≠ d := fun e => h.ab (by rw [← e,add_sub_cancel])
  have v : b-a ≠ -d := by
    intro e
    apply h.ba
    have eq : a-b = d := by rw [← neg_sub b a,e,neg_neg]
    rw [← eq,add_sub_cancel]
  have := tab _ h.adj _ h.dir u v
  simpa only [Adj,sub_add_eq_sub_sub,add_sub_right_comm b d a] using this

theorem avoid (h : Across a b d) {x : Site}
    (m : Ray (a+d) d x ∨ Ray (b+d) d x) : x ≠ a ∧ x ≠ b := by
  have aa := ahead_not_near h.dir (a := a) (Or.inl rfl) (forward h.dir a).ne.symm
  have bb := ahead_not_near h.dir (a := b) (Or.inl rfl) (forward h.dir b).ne.symm
  have ab := ahead_not_near h.dir (Or.inr h.adj) h.ab
  have ba := ahead_not_near h.dir (Or.inr h.adj.symm) h.ba
  constructor <;> rintro rfl <;> exact m.elim (by assumption) (by assumption)

end Across
end Ratio
