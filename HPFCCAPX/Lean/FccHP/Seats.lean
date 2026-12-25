module

public import FccHP.RowReading

/-! Seat records the actual placement of a word index within a given
axial distance of the origin of row s. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T} {s a b l r m : ℕ}
  {i j i' j' : ℤ} {x y : Idx w} {A B C : ℕ → Idx w}

structure Seat (f : Fold w) (v : Site) (P : ℕ → f.Post L R T)
    (s b : ℕ) (x : Idx w) (i : ℤ) : Prop where
  bound : Small b i
  site : f.pos x = onRow (f.pos (P s).i) v i

theorem Seat.pad (u : f.Seat v P s b x i) (room : b < n) :
    -(n : ℤ) < i ∧ i < n := by
  have := u.bound
  unfold Small at this
  omega

theorem Seat.enlarge (u : f.Seat v P s b x i) (le : b ≤ m) : f.Seat v P s m x i := by
  have := u.bound
  unfold Small at this
  exact ⟨by unfold Small; omega,u.site⟩

theorem Seat.shift (u : f.Seat v P s b x i) (d : Small 1 (j-i)) : Small (b+1) j := by
  have := u.bound
  unfold Small at *
  omega

theorem Seat.ne (u : f.Seat v P s b x i) (t : f.Seat v P s m y j) (diff : x ≠ y) :
    i ≠ j := by
  rintro rfl
  exact diff (f.unique (u.site.trans t.site.symm))

namespace Channel
variable (g : f.Channel L R T v n h P)
include g

theorem same (u : f.Seat v P s b x i) (t : f.Seat v P s m x j) : i = j :=
  onRow.injective g.axis.direction (u.site.symm.trans t.site)

theorem forward (lt : s < h) (room : b < n) (u : f.Seat v P s b x i)
    (step : L.Connects x (P s).tag y (P (s+1)).tag.flip) (mid : Center y) :
    ∃ j, f.Seat v P (s+1) (b+1) y j := by
  obtain ⟨d,g',_⟩ := g.read lt
  obtain ⟨j,near,e⟩ := g'.cross d (u.pad room) u.site step mid
  exact ⟨j,u.shift near,e⟩

theorem backward (lt : s < h) (room : b < n) (u : f.Seat v P (s+1) b y j)
    (step : L.Connects x (P s).tag y (P (s+1)).tag.flip) (mid : Center x) :
    ∃ i, f.Seat v P s (b+1) x i := by
  obtain ⟨d,_,g'⟩ := g.read lt
  obtain ⟨i,near,e⟩ := g'.cross (Ne.symm d) (u.pad room) u.site step.symm mid
  exact ⟨i,u.shift near,e⟩

theorem close_turn (lt : s < h) (room : b < n) (u : f.Seat v P s b x i)
    (step : L.Connects x (P s).tag y (P s).tag) (mid : Center y) :
    ∃ j, (j = i+1 ∨ j = i-1) ∧ f.Seat v P s (b+1) y j := by
  obtain ⟨d,g',_⟩ := g.read lt
  obtain ⟨j,near,e⟩ := g'.turn d (u.pad room) u.site step mid
  exact ⟨j,near,u.shift (by unfold Small; omega),e⟩

theorem open_turn (entry : f.Entry L R T v n P) (le : s ≤ h) (room : b < n)
    (u : f.Seat v P s b x i) (step : L.Connects x (P s).tag.flip y (P s).tag.flip)
    (mid : Center y) : ∃ j, (j = i+1 ∨ j = i-1) ∧ f.Seat v P s (b+1) y j := by
  have result : ∃ j, (j = i+1 ∨ j = i-1) ∧ f.pos y = onRow (f.pos (P s).i) v j := by
    cases s with
    | zero =>
      obtain ⟨_,cut⟩ := entry
      exact ReadFrom.turn cut.read.1 (fun e => Tag.target_ne L.guard.size _ (congrArg Tag.label e))
        (u.pad room) u.site step mid
    | succ s =>
      obtain ⟨d,_,g'⟩ := g.read (s := s) le
      exact g'.turn (Ne.symm d) (u.pad room) u.site step mid
  obtain ⟨j,near,e⟩ := result
  exact ⟨j,near,u.shift (by unfold Small; omega),e⟩

end Channel
end FccHP.Fold
