module

public import HP3D.StripRays

/-! Checking an outward route by removing one leg at a time. Instructions encode which leg, the new endpoint, and an optional corner. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

def stepOk (M x y u w : ℕ) : Bool :=
  M.testBit x && adjacent (point x) (point y) && adjacent (point x) (point u) &&
  (w == 0 || ((erase M x).testBit (w-1) && adjacent (point x) (point (w-1)) &&
    adjacent (point (w-1)) (point u)))

def reduce (M x w : ℕ) :=
  if w=0 then erase M x else erase (erase M x) (w-1)

theorem step_valid {M x y u w k : ℕ} (h : stepOk M x y u w = true)
    (p : Travel (zone (reduce M x w)) (point u) (point y) k) :
    Travel (zone M) (point x) (point y) (k+2) := by
  simp only [stepOk,Bool.and_eq_true,Bool.or_eq_true,adj_iff,beq_iff_eq] at h
  obtain ⟨⟨⟨m,a⟩,b⟩,r⟩ := h
  obtain ⟨c,d⟩ := erased m
  by_cases f : w=0
  · simp only [reduce,f,ite_true] at p
    exact p.move b a c ((atPoint ..).mpr m) d
  simp only [reduce,ite_eq_right f] at p
  obtain ⟨⟨g,i⟩,j⟩ := r.resolve_left f
  obtain ⟨t,e⟩ := erased g
  exact p.corner i j b a (fun z => c (e z)) t ((atPoint ..).mpr m)
    (d ((atPoint ..).mpr g)) (e.trans d)

def check : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], M, i, j => terminal M i j
  | h::l, M, i, j =>
    let x := if h%2=0 then i else j
    let y := if h%2=0 then j else i
    let u := h/2%2048
    let w := h/4096
    stepOk M x y u w && check l (reduce M x w) u y

theorem check_sound (l : List ℕ) (M i j : ℕ) (e : check l M i j = true) :
    Travel (zone M) (point i) (point j) (2*l.length+3) := by
  induction l generalizing M i j with
  | nil => exact rays e
  | cons h l ih =>
    rw [List.length_cons,show 2*(l.length+1)+3=2*l.length+3+2 by omega]
    by_cases f : h%2=0
    · simp only [check,f,ite_true,Bool.and_eq_true] at e
      exact step_valid e.1 (ih _ _ _ e.2)
    simp only [check,ite_eq_right f,Bool.and_eq_true] at e
    exact (step_valid e.1 (ih _ _ _ e.2)).flip

structure Lane where
  M : ℕ
  i : ℕ
  j : ℕ
  script : List ℕ

def Lane.ok (c : Lane) := decide (c.script.length ≤ 60) && check c.script c.M c.i c.j

theorem Lane.valid (c : Lane) (h : c.ok = true) :
    Travel (zone c.M) (point c.i) (point c.j) 123 := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  have := of_decide_eq_true a
  exact (check_sound _ _ _ _ b).mono (Set.Subset.refl _) (by omega)

end Detour

end HP3D.Profile.Runs.Strip
