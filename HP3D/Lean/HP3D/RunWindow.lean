module

public import HP3D.UpgradeBudget

/-! Backward windows on a row, used for both kinds of relay. The first member pins down the run length. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Transfer
open Run Terminal Trade EvenRun Extension

def depths : Finset ℕ := {2,3,4}
theorem range_depth {n : ℕ} (h : n ∈ depths) : 2 ≤ n ∧ n ≤ 4 := by
  simp only [depths,mem_insert,mem_singleton] at h
  omega

def back : ℕ → Scene → Scene
  | 0,z => z
  | n+1,z => back n (p z)

def earlierAt : ℕ → Test → Test
  | 0,f => f
  | n+1,f => previous (earlierAt n f)

def allOf : ℕ → Test → Test
  | 0,_ => fun _ _ => true
  | n+1,f => bothAt f (previous (allOf n f))

def prefixD (n : ℕ) := bothAt (allOf n missed) (earlierAt (n-1) firstD)
def prefixAt (n : ℕ) (z : Scene) :=
  (∀ i < n, D (back i z)) ∧ F (back (n-1) z)

theorem uniform {α : Type} (s : Finset α) {P : Scene → α → Prop}
    (h : ∀ n ∈ s, ∀ᶠ z in bulk, P z n) : ∀ᶠ z in bulk, ∀ n ∈ s, P z n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert n s _ ih =>
    filter_upwards [h n (mem_insert_self ..),ih (fun m e => h m (mem_insert_of_mem e))]
      with z a b m e
    rcases mem_insert.mp e with rfl|e
    · exact a
    exact b _ e

theorem back_test (n : ℕ) : ∀ᶠ z in bulk, ∀ f, sees (earlierAt n f) z ↔ sees f (back n z) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ _ => Iff.rfl
  | succ n ih =>
    filter_upwards [pre,before.via ih] with z a b f
    rw [earlierAt,a,b,back]

theorem all_test (n : ℕ) : ∀ᶠ z in bulk, ∀ f, sees (allOf n f) z ↔
    ∀ i < n, sees f (back i z) := by
  induction n with
  | zero =>
    filter_upwards with z f
    simp [read_test,allOf]
  | succ n ih =>
    filter_upwards [pre,before.via ih] with z a b f
    rw [allOf,signal_and,a,b]
    constructor
    · rintro ⟨v,d⟩ (_|i) g
      · exact v
      exact d i (by omega)
    exact fun h => ⟨h 0 (by omega),fun i g => h (i+1) (by omega)⟩

theorem prefix_test (n : ℕ) : ∀ᶠ z in bulk, sees (prefixD n) z ↔ prefixAt n z := by
  filter_upwards [all_test n,back_test (n-1)] with z a b
  rw [prefixD,signal_and,a,b]; rfl

theorem back_via {P : Scene → Prop} (n : ℕ) (h : ∀ᶠ z in bulk, P z) :
    ∀ᶠ z in bulk, P (back n z) := by
  induction n with
  | zero => exact h
  | succ n ih => exact before.via ih

theorem back_succ (n : ℕ) (z : Scene) : back (n+1) z = p (back n z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => exact ih (p z)

theorem boundary : ∀ᶠ z in bulk, ∀ n ∈ depths, prefixAt n z → ¬D (back n z) := by
  apply uniform
  intro n h
  filter_upwards [back_via (n-1) first_iff] with z e u
  have b := (e.mp u.2).2
  have k := (range_depth h).1
  rwa [show back n z = p (back (n-1) z) by rw [← back_succ,Nat.sub_add_cancel (by omega)]]

theorem unique : ∀ᶠ z in bulk, ∀ n ∈ depths, ∀ m ∈ depths,
    prefixAt n z → prefixAt m z → n = m := by
  filter_upwards [boundary] with z b n e m g u v
  exact le_antisymm (le_of_not_gt fun h => b m g v (u.1 m h))
    (le_of_not_gt fun h => b n e u (v.1 n h))

end Transfer
end Scene
end
end HP3D.Profile
