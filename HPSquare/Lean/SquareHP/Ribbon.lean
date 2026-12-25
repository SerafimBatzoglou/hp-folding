module

public import SquareHP.Reads

/-! A ribbon records both the full five-lane traces and where the
    original word ranks land. Each local region includes both ends. -/
@[expose] public section
namespace SquareHP.Draw

abbrev Times := ℕ → ℕ → ℕ
abbrev Positions := ℕ → ℕ → Site
abbrev Regions := ℕ → Site → Prop

structure Ribbon (c : Times) (v : Positions) (a b : ℕ) (R : Regions) : Prop where
  lane : ∀ r, r ≤ 4 → Reads (c r) (v r) a b (R r)
  exclusive : ∀ r, r ≤ 4 → ∀ t, t ≤ 4 → ∀ p, R r p → R t p → r = t

def extent (S : ℕ → Regions) (a b : ℕ) : Regions :=
  fun r p => ∃ k, a ≤ k ∧ k < b ∧ S k r p

/-- A test on whole allowed regions. Different spacers may only
    meet on one lane at the common end of consecutive spacers. -/
def Compatible (v : Positions) (a b : ℕ) (S : ℕ → Regions) :=
  ∀ i j, a ≤ i → i < j → j < b → ∀ r, r ≤ 4 → ∀ t, t ≤ 4 →
    ∀ p, S i r p → S j t p → i+1 = j ∧ r = t ∧ p = v r j

namespace Ribbon
variable {c : Times} {v : Positions} {a b : ℕ} {S : ℕ → Regions}

theorem assembled_lane (r : ℕ) (hr : r ≤ 4) (time : Monotone (c r)) (ab : a < b)
    (each : ∀ k, a ≤ k → k < b → Ribbon c v k (k+1) (S k))
    (safe : Compatible v a b S) :
    Reads (c r) (v r) a b (extent S a b r) := by
  induction b, ab using Nat.le_induction with
  | base =>
    have eq : extent S a (a+1) r = S a r := by
      funext p
      apply propext
      constructor
      · rintro ⟨k,l,h,u⟩
        rwa [show k = a by omega] at u
      exact fun h => ⟨a,le_rfl,by omega,h⟩
    rw [eq]
    exact (each _ le_rfl (by omega)).lane r hr
  | succ b ab ih =>
    have e := ih (fun k l h => each k l (by omega)) (fun i j lo lt hi => safe i j lo lt (by omega))
    apply e.join ((each b (by omega) (by omega)).lane r hr) (by omega) (by omega) time
    · rintro p ⟨k,h,l,t⟩ u
      exact (safe k b h l (by omega) r hr r hr p t u).2.2
    · rintro p ⟨k,h,l,t⟩
      exact ⟨k,h,by omega,t⟩
    exact fun _ u => ⟨b,by omega,by omega,u⟩

theorem assemble (time : ∀ r, r ≤ 4 → Monotone (c r)) (ab : a < b)
    (each : ∀ k, a ≤ k → k < b → Ribbon c v k (k+1) (S k))
    (safe : Compatible v a b S) :
    Ribbon c v a b (extent S a b) := by
  refine ⟨fun r hr => assembled_lane r hr (time r hr) ab each safe,?_⟩
  rintro r hr t ht p ⟨i,h,l,u⟩ ⟨j,g,k,w⟩
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (safe i j h lt k r hr t ht p u w).2.1
  · subst j
    exact (each i h l).exclusive r hr t ht p u w
  exact (safe j i g gt l t ht r hr p w u).2.1.symm

end Ribbon
end SquareHP.Draw
