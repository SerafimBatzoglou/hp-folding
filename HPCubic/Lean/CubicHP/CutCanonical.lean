module

public import CubicHP.CutMirror

/-! Express each individual track in its pricing direction. All four
drawings can now use the same order, orientation and clipping rule. -/
@[expose] public section
namespace CubicHP.Ratio
noncomputable section
open Slide Weave

namespace Slide.Scene

def read (rev : Bool) (last i : ℕ) := if rev then last-i else i

def along (c : Scene) (o b : Bool) (i : ℕ) :=
  c.base b + read (c.rev o) (c.n-1) i

def elapsed (c : Scene) (w : Word) (o b : Bool) (i : ℕ) :=
  read (c.rev o) (c.duration w o b)
    (c.mark w o (c.along o b i) - c.startAt w o b)

def hydrophobic (c : Scene) (w : Word) (o b : Bool) (i : ℕ) :=
  letter w (c.zero w) (c.startAt w o b + read (c.rev o) (c.duration w o b) i)

def owe (c : Scene) (o b : Bool) (i : ℕ) := c.s.bonus (c.pin o (c.along o b i))

def required (c : Scene) (o b : Bool) :=
  ∑ i ∈ Finset.range (c.n-4), c.owe o b (i+1)

structure Canonical (c : Scene) (w : Word) (o b : Bool) (f : Line) : Prop where
  run : Weave.Run f (c.duration w o b)
  clear : ∀ i ≤ c.duration w o b, Clear c.n (f i)
  pins : ∀ i < c.n, f (c.elapsed w o b i) = ((i : ℤ),(i : ℤ),0)
  earn : Wins f (c.duration w o b) (c.hydrophobic w o b) (c.required o b)

def chronological (c : Scene) (w : Word) (o b : Bool) (f : Line) : Line :=
  if c.rev o then reflected c.n (c.duration w o b) f else f

def install (c : Scene) (w : Word) (T : Tracks) : Tracks :=
  fun o b i => place (2*c.n) o (c.base b) (c.chronological w o b (T o b) i)

variable {c : Scene} {w : Word} {o b : Bool} {f : Line} {i : ℕ}

theorem required_eq (c : Scene) (o b : Bool) : c.required o b = c.quota o b := by
  have h : c.strip o (c.base b) =
      (Finset.range (c.n-4)).image (fun i => c.along o b (i+1)) := by
    ext j
    rw [Schedule.mem_strip,Finset.mem_image]
    simp only [Finset.mem_range,Schedule.margin,along,read]
    cases c.rev o <;> simp only [Bool.false_eq_true,↓reduceIte]
    · constructor
      · intro u
        exact ⟨j-(c.base b+1),by omega,by omega⟩
      rintro ⟨a,l,rfl⟩
      omega
    constructor
    · intro u
      exact ⟨c.base b+c.n-2-j,by omega,by omega⟩
    rintro ⟨a,l,rfl⟩
    omega
  rw [quota,h,Finset.sum_image]
  · rfl
  intro i u j v e
  rw [Finset.mem_coe,Finset.mem_range] at u v
  change c.along o b (i+1) = c.along o b (j+1) at e
  unfold along read at e
  split at e <;> omega

namespace Canonical
variable (h : c.Canonical w o b f)
include h

theorem chrono_run : Weave.Run (c.chronological w o b f) (c.duration w o b) := by
  unfold chronological
  split
  · exact reflected_run c.n h.run
  exact h.run

theorem chrono_clear (l : i ≤ c.duration w o b) :
    Clear c.n (c.chronological w o b f i) := by
  unfold chronological
  split
  · exact (h.clear _ (Nat.sub_le _ _)).mirrored
  exact h.clear _ l

theorem chrono_pin (l : i < c.n) :
    c.chronological w o b f (c.mark w o (c.base b+i) - c.startAt w o b) = ((i : ℤ),(i : ℤ),0) := by
  cases e : c.rev o
  · simpa [chronological,e,elapsed,along,read] using h.pins _ l
  have a := h.pins (c.n-1-i) (by omega)
  simp only [elapsed,along,read,e,↓reduceIte,Nat.sub_sub_self (show i ≤ c.n-1 by omega)] at a
  simp [chronological,e,reflected,a,mirror,X,Y,Z]
  omega

theorem chrono_earn : Wins (c.chronological w o b f) (c.duration w o b)
    (fun i => letter w (c.zero w) (c.startAt w o b + i)) (c.quota o b) := by
  have a := h.earn
  rw [required_eq] at a
  unfold hydrophobic at a
  unfold chronological
  split <;> rename_i e
  · apply reflected_wins
    simpa [read,e] using a
  simpa [read,e] using a

end Canonical

theorem fits_install {T : Tracks} (g : c.OK w) (h : ∀ o b, c.Canonical w o b (T o b)) :
    c.Fits w (c.install w T) := by
  constructor
  · intro o b
    have r := (h o b).chrono_run
    exact ⟨fun i u j v e => r.simple i u j v (place_inj _ _ _ e),
      fun i u => place_adj _ _ _ (r.step i u)⟩
  · exact fun o b _ l => clear_place g.pos o b ((h o b).chrono_clear l)
  · intro o b i a v
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
    have l : j < c.n := by omega
    rw [install,(h o b).chrono_pin l,diagonal_place o b l]
  exact fun o b => (h o b).chrono_earn.place _ _ _

end Slide.Scene

namespace Frontier.Interval.Edit

def CanonicalReady : Prop :=
  ∀ t u, ∃ T : Word → Tracks,
    Cost.Plots (fun w => let c := chosen w t u
                         candidate w t u (c.path w (c.install w (T w)))) ∧
    ∀ w, useCut w t u → ∀ o b, (chosen w t u).Canonical w o b (T w o b)

theorem CanonicalReady.tracks (r : CanonicalReady) : TracksReady := by
  intro t u
  obtain ⟨T,p,d⟩ := r t u
  exact ⟨fun w => (chosen w t u).install w (T w),p,fun w h =>
    Scene.fits_install (chosen_ok h) (d w h)⟩

end Frontier.Interval.Edit

theorem canonical_suffices (d : Frontier.Interval.Edit.CanonicalReady) : Target :=
  tracks_suffice d.tracks

end
end CubicHP.Ratio
