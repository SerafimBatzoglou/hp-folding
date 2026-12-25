module

public import HP3D.StripSwitch

/-! Checked rows with optional branching on single versus longer interior gaps. A request can use any allowed compression separately at each position. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

def honorsAll (T : ℕ) : List Arc → ℕ → Bool
  | [], _ => true
  | c::l, d => honors T c (d%4096) && honorsAll T l (d/4096)

def checkOne (p : Panel) (n T d b : ℕ) :=
  let l := decode n b
  p.check (draw l p.finish) && honorsAll T l d

def paired (f : ℕ → ℕ → Bool) : List ℕ → List ℕ → Bool
  | [], [] => true
  | d::ds, b::bs => f d b && paired f ds bs
  | _, _ => false

structure Row where
  terms : ℕ
  paths : List ℕ

def Row.ok (p : Panel) (n T : ℕ) (r : Row) :=
  match r.paths with
  | [b] => checkOne p n T r.terms b
  | l => paired (checkOne p n T) (variants n r.terms) l

structure Batch where
  panel : Panel
  count : ℕ
  donors : Claims
  rows : List Row

def Batch.ok (b : Batch) :=
  b.panel.ok && confirm b.panel b.donors &&
  b.rows.all (Row.ok b.panel b.count (thresholds b.donors))

variable {p : Panel} {D : Finset Site} {n d u T b : ℕ} {w : Gaps}

theorem Request.uses (g : Covers D T) (h : Request n d w u)
    (e : honorsAll T (decode n b) d = true) :
    Uses D (decode n b) w u := by
  induction h generalizing b with
  | nil => exact .nil
  | cons a _ ih =>
    simp only [decode,honorsAll,Bool.and_eq_true] at e
    exact .cons (a.use g e.1) (ih e.2)

theorem paired_get {f : ℕ → ℕ → Bool} {l r : List ℕ}
    (h : paired f l r = true) (i : d ∈ l) : ∃ b, f d b = true := by
  induction l generalizing r with
  | nil => simp at i
  | cons a l ih =>
    cases r with
    | nil => contradiction
    | cons b r =>
      simp only [paired,Bool.and_eq_true] at h
      rcases List.mem_cons.mp i with rfl|i
      · exact ⟨_,h.1⟩
      exact ih h.2 i

def Grants (p : Panel) (n d : ℕ) :=
  ∀ {w u}, Request n d w u → ∀ z,
    Section w p.x p.y z p.n (p.more z) (125*n) (p.price+2*u)

theorem grants {r : Row} (a : p.ok = true) (g : Covers p.bank T)
    (k : Row.ok p n T r = true) : Grants p n r.terms := by
  intro w u h z
  unfold Row.ok at k
  split at k
  next b _ =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp k
    exact tested a x (h.uses g y) z
  next =>
    obtain ⟨i,j,f⟩ := h.select
    obtain ⟨b,e⟩ := paired_get k j
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp e
    exact tested a x (f.uses g y) z

theorem Batch.grants {b : Batch} (h : b.ok = true) {r : Row} (e : r ∈ b.rows) :
    Grants b.panel b.count r.terms := by
  simp only [Batch.ok,Bool.and_eq_true,List.all_eq_true] at h
  exact Detour.grants h.1.1 (verified h.1.2) (h.2 _ e)

end Detour

end HP3D.Profile.Runs.Strip
