module

public import HP3D.StripBurstReport

/-! Grouped summaries and acyclic references for independently checkable portions of the graph. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

open Train

namespace Run

abbrev Bank := ℕ → List ℕ

def Known (t : Bool → List Shape) (A : Offers) (bank : Bank) (b : ℕ) :=
  ∀ j, j<b → ∀ c ∈ bank j, Ready t A (summary c)

def Link (t : Bool → List Shape) (bank : Bank) (b : ℕ) :=
  ∀ A, Known t A bank b → ∀ c ∈ bank b, Genuine t A (summary c)

/-- Low ten bits are the position, the next eleven give the earlier block number. -/
def source (bank : Bank) (b u : ℕ) : Option Node :=
  let j := (u >>> 10)%2048
  if j < b then (bank j)[u%1024]?.map summary else none

def load (bank : Bank) (b : ℕ) : ℕ → ℕ → Option (List Node)
  | 0, _ => some []
  | n+1, u =>
    match source bank b u with
    | none => none
    | some i => (load bank b n (u >>> 21)).map (i::·)

def block (f : ℕ → Sheet) (bank : Bank) (b n u : ℕ) (s : List ℕ) : Bool :=
  match load bank b n u with
  | none => false
  | some l =>
    match run f l s with
    | none => false
    | some m => (bank b).all (reports (m.take s.length))

variable {t : Bool → List Shape} {A : Offers} {bank : Bank} {f : ℕ → Sheet}
    {b n u : ℕ} {i : Node} {l : List Node} {s : List ℕ}

theorem prior (p : Known t A bank b) (h : source bank b u=some i) : Ready t A i := by
  simp only [source] at h
  split at h
  · rename_i e
    obtain ⟨c,g,rfl⟩ := Option.map_eq_some_iff.mp h
    exact p _ e _ (List.mem_of_getElem? g)
  contradiction

theorem loaded (p : Known t A bank b) (h : load bank b n u=some l) :
    ∀ i ∈ l, Ready t A i := by
  induction n generalizing u l with
  | zero =>
    cases h
    simp
  | succ n ih =>
    rw [load] at h
    split at h
    · contradiction
    rename_i j e
    obtain ⟨m,g,rfl⟩ := Option.map_eq_some_iff.mp h
    intro i v
    rcases List.mem_cons.mp v with rfl|v
    · exact prior p e
    exact ih g i v

theorem link (a : Book t) (e : Verified t f) (h : block f bank b n u s) :
    Link t bank b := by
  intro A p c g
  unfold block at h
  split at h
  · contradiction
  rename_i l m
  split at h
  · contradiction
  rename_i q r
  exact report_ok (exported a e (loaded p m) r) (List.all_eq_true.mp h c g)

end Run

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
