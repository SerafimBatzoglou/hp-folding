module

public import HP3D.SidePlan

/-! All new requests come from retained resources, the two translated columns or a single moved to the vacated center. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Flank

variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {b : Chart} {f : Flags} {q : Token}

def carry (s : Slide) (b : Chart) (f : Flags) (k i : ℕ) (q : Token) :=
  (b k i).has (pathAt s k i) q ∧
    (f k i → q ≠ (pathAt s k i,center)) ∧ (accept s b f k i → q ≠ (pathAt s k i,Tier.base))
def shifted (s : Slide) (f : Flags) (k i : ℕ) (q : Token) :=
  f k i ∧ nearRay s k i q
def plug (s : Slide) (b : Chart) (f : Flags) (k i : ℕ) (q : Token) :=
  accept s b f k i ∧ q = (pathAt s k i+(-1,1),center)

theorem shared (d : Duo) (g : d = .skip ∨ d = .save) :
    ∀ t ∈ (Job.two .near).stock, ((t ∈ (Job.two d).stock ∧ t ≠ (0,center)) ∨
      t.2 ≠ center ∧ (t.1 = (0,-1) ∨ t.1 = (1,-1))) := by
  rcases g with rfl|rfl <;> decide

variable (v : Permits s b f)
include v

theorem classify (h : (chart s b f k i).has (pathAt s k i) q) :
    carry s b f k i q ∨ shifted s f k i q ∨ plug s b f k i q := by
  by_cases a : accept s b f k i
  · rw [receives v a] at h
    obtain ⟨u,m,rfl⟩ := h
    simp [Job.stock,Solo.uses] at m
    rcases m with rfl|rfl
    · left
      refine ⟨?_,fun d => (sends v d a.1).elim,by simp [Patch.offset]⟩
      rw [a.1]
      exact ⟨_,by simp [Job.stock],rfl⟩
    exact .inr (.inr ⟨a,rfl⟩)
  by_cases e : f k i
  · rw [chart,ite_eq_left e] at h
    obtain ⟨u,m,rfl⟩ := h
    obtain ⟨w,d,g⟩ : ∃ w, b k i = .two w ∧ (w = .skip ∨ w = .save) := by
      rcases (v k i e).pair with r|r
      · exact ⟨_,r,.inl rfl⟩
      exact ⟨_,r,.inr rfl⟩
    rcases shared w g u m with ⟨y,x⟩|⟨y,x⟩
    · left
      refine ⟨by rw [d]; exact ⟨_,y,rfl⟩,?_,fun t => (a t).elim⟩
      intro _ j
      obtain ⟨l,o⟩ := Prod.mk.inj j
      exact x (Prod.ext (add_left_cancel (l.trans (add_zero _).symm)) o)
    exact .inr (.inl ⟨e,y,x.imp (fun t => congrArg (pathAt s k i + ·) t) (fun t => congrArg (pathAt s k i + ·) t)⟩)
  rw [chart,ite_eq_right e,ite_eq_right a] at h
  exact .inl ⟨h,fun t => (e t).elim,fun t => (a t).elim⟩

end Flank
end
end HP3D.Lower.Patch
