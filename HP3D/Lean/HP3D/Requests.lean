module

public import HP3D.Dispatch

/-! Return the resources of a paired job to its two contributing
gaps. Each token is now attributed to just one original index. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Tier Mode Job

namespace Line
variable (w : Line)

def owner (i : ℕ) := if w.used i then i-1 else i

def localUse (i : ℕ) (t : Tier) := 0 < Scan.gap w.a i ∧
  (w.used i ∨ w.mode i ≠ lifted) ∧ (t = base ∨ w.used i ∨ 2 ≤ Scan.gap w.a i)

def spare (i : ℕ) := w.mode i = stay ∧
  ∃ h : i < (requests w.a w.m).length, 2 ≤ (requests w.a w.m)[i]

def abroad (i : ℕ) (x : ℤ) (t : Tier) :=
  w.mode i ≠ stay ∧
  ((x = 0 ∧ (w.mode i ≠ over ∨ t = top)) ∨
   (x = -1 ∧ (w.mode i = lifted ∨ (w.mode i = over ∧ t = base))))

inductive Wants (p : Path) (i : ℕ) : Token → Prop
  | station (l : i ≤ w.n) : Wants p i (p i+(-1,0),center)
  | main (l : i < w.n) {t : Tier} (g : t ≠ center) (b : w.localUse i t) :
      Wants p i (p i,t)
  | loaned (l : i < w.n) {t : Tier} (g : t ≠ center) (b : w.spare i) :
      Wants p i (p i+(w.loan i-i,0),t)
  | guest (l : i < w.n) {x : ℤ} {t : Tier} (g : t ≠ center) (b : w.abroad i x t) :
      Wants p i (p i+(x,1),t)

variable {w} {i : ℕ} {p : Path} {t : Token}

theorem routed (l : i < w.n) (d : ¬w.deniedAt i) (m : 2 ≤ Scan.gap w.a i)
    (e : t ∈ (w.extra i).uses) : w.Wants p i (offset (p i) t) := by
  have z {u : Tier} (g : u ≠ center) (v : w.mode i ≠ lifted) : w.Wants p i (p i,u) :=
    .main l g ⟨by omega,.inr v,.inr (.inr m)⟩
  have h : i < w.a.length := l
  cases f : w.mode i with
  | stay =>
    obtain ⟨k,b⟩ := extra_loan h d (by simpa [Scan.gap,h] using m) f
    have use {u : Tier} (g : u ≠ center) :
        w.Wants p i (p i+(w.loan i-i,0),u) := .loaned l g ⟨f,k,b⟩
    rcases w.alloc.near i k b with a|a
    · have g := show w.loan i - (i:ℤ) = -1 by omega
      simp [extra,f,a,Solo.uses,full] at e
      rcases e with rfl|rfl|rfl|rfl <;> simp only [offset,add_zero]
      · rw [← g]; exact use (by decide)
      · rw [← g]; exact use (by decide)
      all_goals exact z (by decide) (by simp [f])
    have g := show w.loan i - (i:ℤ) = 1 by omega
    simp [extra,f,show w.loan i ≠ (i:ℤ)-1 by omega,Solo.uses,full] at e
    rcases e with rfl|rfl|rfl|rfl <;> simp only [offset,add_zero]
    · exact z (by decide) (by simp [f])
    · exact z (by decide) (by simp [f])
    all_goals rw [← g]; exact use (by decide)
  | cross =>
    simp [extra,f,Solo.uses,full] at e
    rcases e with rfl|rfl|rfl|rfl <;> simp only [offset,add_zero]
    · exact z (by decide) (by simp [f])
    · exact z (by decide) (by simp [f])
    all_goals exact .guest l (by decide) (by simp [abroad,f])
  | over =>
    simp [extra,f,Solo.uses,full] at e
    rcases e with rfl|rfl|rfl|rfl <;> simp only [offset,add_zero]
    · exact .guest l (by decide) (by simp [abroad,f])
    · exact z (by decide) (by simp [f])
    · exact z (by decide) (by simp [f])
    exact .guest l (by decide) (by simp [abroad,f])
  | lifted =>
    simp [extra,f,Solo.uses,full] at e
    rcases e with rfl|rfl|rfl|rfl <;> exact .guest l (by decide) (by simp [abroad,f])

theorem alone (l : i < w.n) (d : ¬w.deniedAt i)
    (e : t ∈ (w.single i (Scan.gap w.a i)).uses) : w.Wants p i (offset (p i) t) := by
  unfold single at e
  split at e
  · contradiction
  split at e
  next v =>
    simp [Solo.uses] at e
    subst t
    have c : w.mode i ≠ lifted := by
      intro f
      have k : i < w.a.length := l
      have := w.long i k (by simp [f])
      simp [Scan.gap,k] at v; omega
    simp only [offset,add_zero]
    exact .main l (by decide) ⟨by omega,.inr c,.inl rfl⟩
  exact routed l d (by omega) e

end Line
end
end HP3D.Lower.Patch
