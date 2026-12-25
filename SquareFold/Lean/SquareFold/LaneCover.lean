module

public import SquareFold.LanePeriod

/-! A spacing decision with up to three leaves. Test one gap. The
second test may refine either outcome of the first. -/
@[expose] public section
namespace SquareFold.Lane
open Circle Circle.Partial

variable {k n t c s l y m j : ℕ} {col : Fin n → Bool} {g : Fin n → ℕ}

def Atom (a : ℕ) := a = 0 ∨ Single.One a

def Covered (t k c : ℕ) := ∀ g : Fin k → ℕ, ∃ s l,
  (info k s l).fits g ∧ PathFor t k c s l

def AllHave (g : Fin k → ℕ) (s : ℕ) (p : ℕ → Prop) :=
  ∀ i : Fin k, s.testBit i.val = true → p (g i)

theorem all_zero {g : Fin k → ℕ} (p : ℕ → Prop) : AllHave g 0 p := by
  simp [AllHave]

theorem all_join {g : Fin k → ℕ} {p : ℕ → Prop}
    (a : AllHave g s p) (b : AllHave g l p) : AllHave g (s ||| l) p := by
  intro i h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (a i) (b i)

theorem partition (q : Atom s) (g : Fin k → ℕ) :
    AllHave g s (· = 1) ∨ AllHave g s (· ≠ 1) := by
  by_cases h : AllHave g s (· = 1)
  · exact .inl h
  right
  rcases q with rfl|⟨r,rfl⟩
  · exact all_zero _
  intro i hi eq
  apply h
  intro j hj
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at hi hj
  rwa [show j = i from Fin.ext (hj.symm.trans hi)]

theorem fit_iff {g : Fin k → ℕ} :
    (info k s l).fits g ↔ AllHave g s (· = 1) ∧ AllHave g l (· ≠ 1) := by
  simp only [Info.fits,info,marked_iff,AllHave]

theorem cases_three (hs : Atom s) (hl : Atom l) (hy : Atom y) (one : s=0 ∨ l=0)
    (start : PathFor t k c s l)
    (next : s ≠ 0 ∨ l ≠ 0 → PathFor t k c (l ||| y) s ∧
      (y ≠ 0 → PathFor t k c l (s ||| y))) : Covered t k c := by
  intro g
  by_cases h : (info k s l).fits g
  · exact ⟨s,l,h,start⟩
  have e : s ≠ 0 ∨ l ≠ 0 := by
    by_contra! bad
    exact h (fit_iff.mpr (by rw [bad.1,bad.2]; exact ⟨all_zero _,all_zero _⟩))
  have rev : AllHave g l (· = 1) ∧ AllHave g s (· ≠ 1) := by
    rcases one with rfl|rfl
    · exact ⟨(partition hl g).resolve_right (fun a => h (fit_iff.mpr ⟨all_zero _,a⟩)),all_zero _⟩
    exact ⟨all_zero _,(partition hs g).resolve_left (fun a => h (fit_iff.mpr ⟨a,all_zero _⟩))⟩
  obtain ⟨second,third⟩ := next e
  by_cases h' : AllHave g y (· = 1)
  · exact ⟨_,_,fit_iff.mpr ⟨all_join rev.1 h',rev.2⟩,second⟩
  have b := (partition hy g).resolve_left h'
  exact ⟨_,_,fit_iff.mpr ⟨rev.1,all_join rev.2 b⟩,third (fun eq => h' (eq ▸ all_zero _))⟩

theorem Covered.lift (h : Covered t k c) (v : valid m j col g)
    (size : 2 ≤ k) {f : Fin k → Fin n} (hf : StrictMono f) (e : color k c = col ∘ f) :
    Orbit.HitTarget t g := by
  obtain ⟨s,l,fit,p,ok,bound⟩ := h (merged g f)
  obtain ⟨b,_,_,val,change⟩ := merged_valid v hf size
  rw [e] at ok
  have good : p.test (info k s l) b = true := by
    rcases change with rfl|rfl
    · exact ok
    rw [flip_test]; exact ok
  obtain ⟨accepted,paid⟩ := Path.validated val fit good
  obtain ⟨check,price⟩ := lift_merged hf size g p.plan
  exact ⟨_,check.trans accepted,bound.trans (paid.trans price.ge)⟩

theorem Covered.sublist (h : Covered t k c) (v : valid m j col g)
    (size : 2 ≤ k) (sub : (List.ofFn (color k c)).Sublist (List.ofFn col)) :
    Orbit.HitTarget t g := by
  obtain ⟨emb,he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp sub
  let f : Fin k → Fin n := fun i =>
    (emb (i.cast List.length_ofFn.symm)).cast List.length_ofFn
  apply h.lift v size (f := f)
  · exact fun i j lt => emb.strictMono lt
  funext i
  have b := he (i.cast List.length_ofFn.symm)
  simp only [List.get_ofFn] at b
  exact b

end SquareFold.Lane
