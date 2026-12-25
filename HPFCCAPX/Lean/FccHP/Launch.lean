module

public import FccHP.Pattern

/-! Identify the four forced families of departures at each marker.
The third letter lies in the specified row, with an axial change of
at most one. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {N k : ℕ} {x y d v p q : Site} {l u : ℤ → ℤ}
  {z j : ℤ}

namespace Panel
variable (a : f.Panel N)

def Launch (k : ℕ) (j target : ℤ) (first second : Site) :=
  ∃ i : Idx w, LongTip k i ∧ f.pos i = first ∧ f.prefixPath i 1 = second ∧
    ∃ r, j-1 ≤ r ∧ r ≤ j+1 ∧ a.Pair target r (f.prefixPath i 2)

theorem launch (g : f.RegularBox a.origin N k) (len : 3 ≤ k)
    (sz : -(N : ℤ)+1 < z ∧ z < (N : ℤ)-1)
    (sj : -(N : ℤ)+1 < j ∧ j < (N : ℤ)-1)
    (h : a.Pair z j x) (r : a.Pair z j y) (one : f.marks x = {y}) :
    (a.BendRow (z-1) → a.Launch k j (z+1) x y) ∧
    (a.BendRow (z+1) → a.Launch k j (z-1) x y) := by
  have m : Small N z := by unfold Small; omega
  have l : Small N j := by unfold Small; omega
  have point : x ∈ box (3*N+4) a.origin := by
    rcases h with eq|eq
    · rw [eq]; exact box_mono (a.base_near m l) (by omega)
    · rw [eq]; exact box_mono (a.outer_near m l) (by omega)
  obtain ⟨i,eq,t,w'⟩ := path_of_tip g point y one (by omega)
  have start : a.Pair z j (f.prefixPath i 0) := by rw [prefix_start,eq]; exact h
  have next : a.Pair z j (f.prefixPath i 1) := by rw [w']; exact r
  rcases a.depart sz sj (f.arm_path t) (by omega) start next with ⟨b,_,e⟩|⟨b,_,e⟩
  · refine ⟨fun _ => ⟨i,t,eq,w',?_⟩,fun bad => (b bad).elim⟩
    rcases e with e|e
    · exact ⟨j,by omega,by omega,e.symm ▸ a.down_pair _ _⟩
    · exact ⟨j-1,by omega,by omega,e.symm ▸ a.down_pair _ _⟩
  · refine ⟨fun bad => (b bad).elim,fun _ => ⟨i,t,eq,w',?_⟩⟩
    rcases e with e|e
    · exact ⟨j,by omega,by omega,e.symm ▸ a.up_pair _ _⟩
    · exact ⟨j+1,by omega,by omega,e.symm ▸ a.up_pair _ _⟩

end Panel

namespace Rising
variable (a : f.Rising x d v p q N k l u)

/-- Top P at z goes left, bottom P at z goes right. Top H at z+1
goes right and bottom H at z-1 goes left. -/
theorem launches (m : Deep N z) (sj : -(N : ℤ)+1 < j ∧ j < (N : ℤ)-1)
    (h : Marker l u z) :
    a.slab.top.Launch k j (z-1) (a.slab.top.outer z j) (a.slab.top.base z j) ∧
    a.slab.bottom.Launch k j (z+1) (a.slab.bottom.outer z j) (a.slab.bottom.base z j) ∧
    a.slab.top.Launch k j (z+2) (a.slab.top.base (z+1) j) (a.slab.top.outer (z+1) j) ∧
    a.slab.bottom.Launch k j (z-2) (a.slab.bottom.base (z-1) j) (a.slab.bottom.outer (z-1) j) := by
  obtain ⟨lo,hi⟩ := a.before_after m h
  unfold Deep at m
  obtain ⟨pt,pb⟩ := a.toStrip.peaks (by omega) h
  have lt : 3 ≤ k := by have := a.long; omega
  have tgt : -(N : ℤ) < j ∧ j < N := by omega
  have top0 := a.slab.top.peak_mark (by omega) tgt pt
  have bot0 := a.slab.bottom.peak_mark (by omega) tgt pb
  have top1 := a.slab.top.valley_mark (by omega) tgt hi
  have bot1 := a.slab.bottom.valley_mark (by omega) tgt lo
  refine ⟨?_,?_,?_,?_⟩
  · exact (a.slab.top.launch (z := z) a.good lt (by omega) sj
      (.inr rfl) (.inl rfl) top0).2 (.inr hi)
  · exact (a.slab.bottom.launch (z := z) a.good lt (by omega) sj
      (.inr rfl) (.inl rfl) bot0).1 (.inr lo)
  · have go := (a.slab.top.launch (z := z+1) a.good lt (by omega) sj
      (.inl rfl) (.inr rfl) top1).1
    rw [add_sub_cancel_right,show z+1+1 = z+2 by omega] at go
    exact go (.inl pt)
  · have go := (a.slab.bottom.launch (z := z-1) a.good lt (by omega) sj
      (.inl rfl) (.inr rfl) bot1).2
    rw [sub_add_cancel,show z-1-1 = z-2 by omega] at go
    exact go (.inl pb)

end Rising
end FccHP.Fold
