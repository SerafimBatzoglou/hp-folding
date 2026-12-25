module

public import HP3D.StripFlexReport

/-! Composition by numerical references to earlier blocks. Twelve bits select an entry and twenty bits select its block. -/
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

abbrev Bank := ℕ → List ℕ

def Known (q : Plan) (A : Offers) (bank : Bank) (b : ℕ) :=
  ∀ j, j<b → ∀ c ∈ bank j, Ready q A (summary c)

def Link (q : Plan) (bank : Bank) (b : ℕ) :=
  ∀ A, Known q A bank b → ∀ c ∈ bank b, Genuine q A (summary c)

/-- Use a strictly earlier block, including block zero for a restart. -/
def source (bank : Bank) (b u : ℕ) : Option Lane.Node :=
  let j := (u >>> 12)%1048576
  if j < b then (bank j)[u%4096]?.map summary else none

def load (bank : Bank) (b : ℕ) : ℕ → ℕ → Option (List Lane.Node)
  | 0, _ => some []
  | n+1, u =>
    match source bank b u with
    | none => none
    | some i => (load bank b n (u >>> 32)).map (i::·)

def block (q : Plan) (bank : Bank) (b n u : ℕ) (s : List ℕ) : Bool :=
  match load bank b n u with
  | none => false
  | some l =>
    match run q l s with
    | none => false
    | some m => (bank b).all (reports (m.take s.length))

variable {q : Plan} {A : Offers} {bank : Bank}
    {b n u : ℕ} {i : Lane.Node} {l : List Lane.Node} {s : List ℕ}

theorem prior (p : Known q A bank b) (h : source bank b u=some i) : Ready q A i := by
  simp only [source] at h
  split at h
  · rename_i e
    obtain ⟨c,g,rfl⟩ := Option.map_eq_some_iff.mp h
    exact p _ e _ (List.mem_of_getElem? g)
  cases h

theorem loaded (p : Known q A bank b) (h : load bank b n u=some l) :
    ∀ i ∈ l, Ready q A i := by
  induction n generalizing u l with
  | zero =>
    cases h
    simp
  | succ n ih =>
    rw [load] at h
    split at h
    · cases h
    rename_i j e
    obtain ⟨m,g,rfl⟩ := Option.map_eq_some_iff.mp h
    intro i v
    rcases List.mem_cons.mp v with rfl|v
    · exact prior p e
    exact ih g i v

theorem link (h : block q bank b n u s) :
    Link q bank b := by
  intro A p c g
  unfold block at h
  split at h
  · cases h
  rename_i l m
  split at h
  · cases h
  rename_i out r
  exact report_ok (exported (loaded p m) r) (List.all_eq_true.mp h c g)

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
