module

public import SquareFold.RayCheck
public import SquareFold.Region

/-! Further refine an odd-gap decision tree by inspecting whether
particular even gaps are two. All other even gaps remain unrestricted. -/
@[expose] public section
namespace SquareFold.Circle.Partial
open Orbit

variable {n m : ℕ} {c : Fin n → Bool} {g : Fin n → ℕ} {s : Info n}
  {two four : List (Fin n)}

def Fits (s : Info n) (two four : List (Fin n)) (g : Fin n → ℕ) :=
  s.fits g ∧ (∀ i ∈ two, g i = 2) ∧ (∀ i ∈ four, g i ≠ 2)

def trial (c : Fin n → Bool) (s : Info n) (two four : List (Fin n)) (wide : Bool)
    (i : Fin n) : ℕ :=
  if c i = c (next i) then
    if i ∈ two then 2 else if wide ∨ i ∈ four then 4 else 2
  else if i ∈ s.unit then 1 else 3

def ready (c : Fin n → Bool) (s : Info n) :=
  decide (∀ i, c i ≠ c (next i) → i ∈ s.unit ∨ i ∈ s.long)

theorem trials (v : valid m 0 c g) (f : Fits s two four g) (ok : ready c s = true) :
    Bands (trial c s two four false) (trial c s two four true) g := by
  intro i
  have pos := v.2.2.1 i
  have par := v.2.2.2.1 i
  by_cases h : c i = c (next i)
  · have p := par.mpr h
    by_cases t : i ∈ two
    · have e := f.2.1 _ t
      simp only [trial,h,t,ite_true]
      constructor <;> omega
    by_cases b : i ∈ four
    · have e := f.2.2 _ b
      simp [trial,h,t,b]
      constructor <;> omega
    simp [trial,h,t,b]
    constructor <;> omega
  have p := mt par.mp h
  by_cases t : i ∈ s.unit
  · have e := f.1.1 _ t
    simp [trial,h,t]
    constructor <;> omega
  have e := f.1.2 _ ((of_decide_eq_true ok i h).resolve_left t)
  simp [trial,h,t]
  constructor <;> omega

inductive Refine (n : ℕ) where
  | odd (i : Fin n) (yes no : Refine n)
  | even (i : Fin n) (short long : Refine n)
  | simple (p : Path n)
  | rich (p : Plan n)

namespace Refine

def test (m : ℕ) (c : Fin n → Bool) : Info n → List (Fin n) → List (Fin n) → Refine n → Bool
  | s,t,f,odd i y z => test m c (s.yes i) t f y && test m c (s.no i) t f z
  | s,t,f,even i y z => test m c s (i::t) f y && test m c s t (i::f) z
  | s,_,_,simple p => p.test s c && decide (rungTarget m ≤ p.value s)
  | s,t,f,rich p => ready c s &&
      p.robust (trial c s t f false) (trial c s t f true) &&
      decide (rungTarget m ≤ p.value (trial c s t f false))

theorem checked (v : valid m 0 c g) (f : Fits s two four g) {a : Refine n}
    (h : test m c s two four a = true) : Wins m g := by
  induction a generalizing s two four with
  | simple p =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨ok,le⟩ := Path.validated v f.1 h.1
    exact ⟨_,ok,h.2.trans le⟩
  | rich p =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨ok,eq⟩ := Plan.robust_sound (trials v f h.1.1) h.1.2
    exact ⟨_,ok,h.2.trans_eq eq⟩
  | odd i y z left right =>
    rw [test,Bool.and_eq_true] at h
    by_cases e : g i = 1
    · apply left _ h.1
      refine ⟨⟨?_,f.1.2⟩,f.2⟩
      simpa only [Info.yes,List.forall_mem_cons] using And.intro e f.1.1
    apply right _ h.2
    refine ⟨⟨f.1.1,?_⟩,f.2⟩
    simpa only [Info.no,List.forall_mem_cons] using And.intro e f.1.2
  | even i y z left right =>
    rw [test,Bool.and_eq_true] at h
    by_cases e : g i = 2
    · apply left _ h.1
      refine ⟨f.1,?_,f.2.2⟩
      exact List.forall_mem_cons.mpr ⟨e,f.2.1⟩
    apply right _ h.2
    refine ⟨f.1,f.2.1,?_⟩
    exact List.forall_mem_cons.mpr ⟨e,f.2.2⟩

theorem row {l : List ℕ} (a : Refine n)
    (h : test m (lowerBits n l) empty [] [] a = true) : Row n m l := by
  intro g v
  exact checked v (by simp [Fits,Info.fits,empty]) h

end Refine
end SquareFold.Circle.Partial
