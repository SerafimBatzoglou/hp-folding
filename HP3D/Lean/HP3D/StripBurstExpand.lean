module

public import HP3D.StripBurstRun

/-! A compact unchecked description of input fields. Each resulting value is tested afresh at entry. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

namespace Run

def expand : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, u =>
    (((u >>> 14)%1048576) <<< (21*(u%16384))) ||| expand n (u >>> 34)

variable {t : Bool → List Shape} {f : ℕ → Sheet}
  {w : List (ℕ × ℕ)} {s : List ℕ}

theorem tested (a : Book t) (e : Verified t f) (r : test f w s) :
    ∃ m, run f (initial w) s = some m ∧
      ∀ P : Node → Prop, Invariant t P → (∀ i ∈ initial w, P i) →
        ∀ i ∈ m, Valid i.value ∧ P i := by
  simp only [test,Bool.and_eq_true,Option.isSome_iff_exists] at r
  obtain ⟨b,m,h⟩ := r
  refine ⟨m,h,fun _ v g => preserve a e v (fun i p => ?_) h⟩
  exact ⟨checked (List.all_eq_true.mp b i p),g i p⟩

end Run

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
