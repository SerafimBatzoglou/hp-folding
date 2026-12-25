module

public import FccHP.Seats

/-! A pass is indexed by chronological row, including both endpoints.
In a backward pass the undirected word joins are read in reverse.
The word definitions are independent of placement. -/
@[expose] public section
namespace FccHP.Alphabet

structure Pass {w : Word} {q k M : ℕ} (L : Alphabet q k M)
    (tag : ℕ → Tag q) (l r : ℕ) (A : ℕ → Idx w) : Prop where
  mid : ∀ s, l ≤ s → s ≤ r → Center (A s)
  step : ∀ s, l ≤ s → s < r → L.Connects (A s) (tag s) (A (s+1)) (tag (s+1)).flip

structure Excursion {w : Word} {q k M : ℕ} (L : Alphabet q k M)
    (tag : ℕ → Tag q) (l r : ℕ) (A B C : ℕ → Idx w) : Prop where
  range : l ≤ r
  first : L.Pass tag l r A
  second : L.Pass tag l r B
  third : L.Pass tag l r C
  close : L.Connects (A r) (tag r) (B r) (tag r)
  start : L.Connects (B l) (tag l).flip (C l) (tag l).flip
  separate : ∀ s, l ≤ s → s ≤ r → A s ≠ C s

end FccHP.Alphabet

namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T} {s a b l r m : ℕ}
  {i j i' j' : ℤ} {x y : Idx w} {A B C : ℕ → Idx w}

def Located (f : Fold w) (v : Site) (P : ℕ → f.Post L R T)
    (l r b : ℕ) (A : ℕ → Idx w) :=
  ∀ s, l ≤ s → s ≤ r → ∃ i, f.Seat v P s b (A s) i

theorem Located.enlarge (loc : f.Located v P l r b A) (le : b ≤ m) :
    f.Located v P l r m A := by
  intro s lo hi
  obtain ⟨i,u⟩ := loc _ lo hi
  exact ⟨i,u.enlarge le⟩

namespace Channel
variable (g : f.Channel L R T v n h P)
include g

theorem locate_forward (top : r ≤ h) (room : b+(r-l) ≤ n)
    (pass : L.Pass (fun s => (P s).tag) l r A) (u : f.Seat v P l b (A l) i) :
    f.Located v P l r (b+(r-l)) A := by
  intro s lo hi
  suffices ∃ j, f.Seat v P s (b+(s-l)) (A s) j by
    obtain ⟨_,seat⟩ := this
    exact ⟨_,seat.enlarge (by omega)⟩
  induction s, lo using Nat.le_induction with
  | base => exact ⟨_,u.enlarge (by omega)⟩
  | succ s low ih =>
    obtain ⟨_,seat⟩ := ih (by omega)
    obtain ⟨_,step⟩ := g.forward (by omega) (by omega) seat (pass.step s low hi)
      (pass.mid _ (by omega) hi)
    exact ⟨_,step.enlarge (by omega)⟩

theorem locate_backward (top : r ≤ h) (room : b+(r-l) ≤ n)
    (pass : L.Pass (fun s => (P s).tag) l r A) (u : f.Seat v P r b (A r) i) :
    f.Located v P l r (b+(r-l)) A := by
  have walk (d s : ℕ) (time : d+s = r) (lo : l ≤ s) :
      ∃ j, f.Seat v P s (b+d) (A s) j := by
    induction d generalizing s with
    | zero =>
      rw [show s = r by omega]
      exact ⟨_,u.enlarge (by omega)⟩
    | succ d ih =>
      obtain ⟨_,seat⟩ := ih (s+1) (by omega) (by omega)
      obtain ⟨_,step⟩ := g.backward (s := s) (by omega) (by omega) seat
        (pass.step s lo (by omega)) (pass.mid _ lo (by omega))
      exact ⟨_,step.enlarge (by omega)⟩
  intro s lo hi
  obtain ⟨_,seat⟩ := walk (r-s) s (by omega) lo
  exact ⟨_,seat.enlarge (by omega)⟩

end Channel
end FccHP.Fold
