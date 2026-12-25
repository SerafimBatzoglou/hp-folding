module

public import HP3D.StripFlexTarget
public import HP3D.StripFiniteOffer

/-! Finite physical score inequalities for the PLAIN and STEEP certificates. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

namespace Base

/-- Occurrences of a positive gap immediately followed by a zero gap.
The final flag has no successor and cannot contribute. -/
def falls : Flags → ℕ
  | [] => 0
  | false :: t => falls t
  | true :: t => (if t.head? = some false then 1 else 0) + falls t

def scoreBound (b g r : ℤ) :=
  ∃ D C : ℕ, ∀ a : Gaps, ∃ p : Path, ∃ u : HP3D.Fits (HP3D.body a) (HP3D.budget D a) p,
    b * a.length - g * positives a - r * falls (flags a) ≤
      200 * ((u.route.toRoute.walk u.span).score : ℤ) + C

theorem plain (f : Flags) :
    Dense.basic f = 200*(f.length : ℤ) - 200*f.count true +
      (720*f.length - 75*f.count true - 112*falls f) := by
  induction f with
  | nil => simp [Dense.basic,falls]
  | cons x t ih =>
    cases x <;>
      simp only [Dense.basic,falls,Train.one_after,Kind.base,Kind.gap,Kind.change,ih,
        List.count_cons,List.length_cons] <;> simp
    · omega
    split_ifs <;> omega

theorem steep (f : Flags) :
    bill .steep f = 200*(f.length : ℤ) - 200*f.count true +
      (744*f.length - 138*f.count true - 145*falls f) := by
  induction f with
  | nil => simp [bill,falls]
  | cons x t ih =>
    cases x <;>
      simp only [bill,falls,Train.steep_zero,Train.one_after,Kind.base,Kind.gap,Kind.change,ih,
        List.count_cons,List.length_cons] <;> simp
    · omega
    split_ifs <;> omega

theorem physical {b g r : ℤ} {F : Flags → ℤ}
    (terms : ∀ f, F f = 200*(f.length : ℤ) - 200*f.count true +
      (b*f.length - g*f.count true - r*falls f)) (h : Verified F) :
    scoreBound b g r := by
  obtain ⟨D,K,credit⟩ := verified_pays h
  refine ⟨D,222600+21200*D+K,fun a => ?_⟩
  obtain ⟨v,t,z⟩ := credit (flags a)
  obtain ⟨p,u,s⟩ := attained D a
  refine ⟨p,u,?_⟩
  have bound := t.bound (le_refl D)
  rw [walk_hits,s]
  rw [terms,flags_count,show (flags a).length = a.length by simp [flags]] at z
  omega

theorem from_plain (p : Proved .plain) : scoreBound 720 75 112 :=
  physical plain (p.cert.verified plain_charge)

theorem from_steep (s : Proved .steep) : scoreBound 744 138 145 :=
  physical steep (s.cert.verified steep_charge)

end Base

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
