module

public import HP3D.Duo

/-! A job owns its initial H and its internal resources. The next
job owns the common endpoint. Only starts and the terminal H
are live. Skipped positions have no resources. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Tier

inductive Job
  | off
  | stop
  | one (j : Solo)
  | two (j : Duo)
  deriving DecidableEq

namespace Job

def stock : Job → List Token
  | off => []
  | stop => [((-1,0),center)]
  | one j => [((-1,0),center)] ++ j.uses
  | two j => [((-1,0),center)] ++ j.uses

def has (j : Job) (p : Pos) (t : Token) := ∃ u ∈ j.stock, offset p u = t
def block (j : Job) (y : ℤ) (p : Pos) := rent y p j.stock
def start (y : ℤ) (p : Pos) := point y (p+(-1,0))

def report (y : ℤ) (p : Pos) : Job → Finset Site
  | off => ∅
  | stop | one _ => {site (start y p)}
  | two j => {site (start y p)} ∪ j.more y p

theorem begins {j : Job} (h : j ≠ off) (y : ℤ) (p : Pos) : start y p ∈ j.block y p := by
  exact ⟨((-1,0),center),by cases j <;> simp [stock] at *,rfl⟩

theorem holds {j : Job} (h : j ≠ off) (y : ℤ) (p : Pos) :
    site (start y p) ∈ report y p j := by cases j <;> simp [report] at *

theorem owns {p : Pos} {c : Cell} {j : Job} {y : ℤ} (e : c ∈ j.block y p) :
    ∃ t, j.has p t ∧ c ∈ land y t := by
  obtain ⟨u,v,w⟩ := e
  exact ⟨_,⟨u,v,rfl⟩,w⟩

theorem next (y : ℤ) (p : Pos) : start y (p+(1,0)) = point y p := by
  rw [start,add_assoc,show ((1,0):Pos)+(-1,0) = 0 by decide,add_zero]

theorem place_one {y : ℤ} (h : valid y) (p : Pos) {j : Solo} {m : ℕ}
    (l : j.accepts m) :
    Placed [m] (insert (start y (p+(1,0))) ((one j).block y p)) (start y p)
      (start y (p+(1,0))) 7 (report y p (one j)) := by
  rw [next,block,stock,rent_append,rent_one,report]
  refine (Solo.physical h p l).mono ?_ le_rfl (by simp [start])
  rintro _ (rfl|rfl|e)
  · exact .inr (.inl rfl)
  · exact .inl rfl
  exact .inr (.inr e)

theorem place_two {y : ℤ} (h : valid y) (p : Pos) {j : Duo} {m n : ℕ}
    (l : j.accepts m n) :
    Placed [m,n] (insert (start y (p+(1,0)+(1,0))) ((two j).block y p)) (start y p)
      (start y (p+(1,0)+(1,0))) 14 (report y p (two j)) := by
  rw [next,block,stock,rent_append,rent_one,report]
  refine (Duo.physical h p l).mono ?_ le_rfl (union_subset_union (by simp [start]) (Subset.refl _))
  rintro _ (rfl|rfl|e)
  · exact .inr (.inl rfl)
  · exact .inl rfl
  exact .inr (.inr e)

end Job
open Job

abbrev Jobs := ℕ → Job

structure Plan (a : Gaps) (b : Jobs) : Prop where
  first : b 0 ≠ off
  last : b a.length = stop
  progress : ∀ i (l : i < a.length), b i ≠ off →
    (∃ j, b i = one j ∧ j.accepts a[i] ∧ b (i+1) ≠ off) ∨
    (∃ j, b i = two j ∧ ∃ r : i+1 < a.length,
      j.accepts a[i] a[i+1] ∧ b (i+1) = off ∧ b (i+2) ≠ off)

abbrev Path := ℕ → Pos
def linear (p : Path) := ∀ i, p (i+1) = p i + (1,0)

variable {y : ℤ} {p : Path} {a : Gaps} {b : Jobs}

theorem Plan.step (h : Plan a b) (g : valid y) (v : linear p)
    {i : ℕ} (l : i < a.length) (f : b i ≠ off) :
    ∃ j, i < j ∧ j ≤ a.length ∧ b j ≠ off ∧ (∀ k, i < k → k < j → b k = off) ∧
      Placed (slice a i j) (insert (start y (p j)) ((b i).block y (p i))) (start y (p i))
        (start y (p j)) (7*(j-i)) (report y (p i) (b i)) := by
  rcases h.progress _ l f with ⟨j,e,c,d⟩|⟨j,e,r,c,w,d⟩
  · refine ⟨i+1,by omega,l,d,by intros; omega,?_⟩
    rw [e,v,slice_one _ _ l,show 7*(i+1-i)=7 by omega]
    exact place_one g _ c
  refine ⟨i+2,by omega,r,d,?_,?_⟩
  · intro k t u; rw [show k=i+1 by omega,w]
  rw [e,v (i+1),v i,slice_two _ _ r,show 7*(i+2-i)=14 by omega]
  exact place_two g _ c

end
end HP3D.Lower.Patch
