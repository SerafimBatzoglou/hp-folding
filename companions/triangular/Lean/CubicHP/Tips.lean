module

public import CubicHP.ToFold

/-! Include one polar tip on both ends of each placed core.
    Every remaining join will contribute exactly steps minus three
    P letters between those two polar tips. -/
@[expose] public section
namespace CubicHP.Build
open Letter Spell
namespace Placed
variable {g m : ℕ} {S : Set Rail} {t : Placed}

def start (t : Placed) : Site := (-1,t.left)
def stop (t : Placed) : Site := (t.last+1,t.right)
def padded (t : Placed) := [(P,t.start)] ++ t.piece ++ [(P,t.stop)]
def text (t : Placed) := [P] ++ core t.source.gates ++ [P]

theorem Legal.pad (h : t.Legal g m S) :
    Trace t.padded t.text t.start t.stop := by
  have one (y : Site) : Trace [(P,y)] [P] y y := ⟨rfl,rfl,rfl,by simp⟩
  have fst := (one t.start).append h.trace (ahead (-1) _)
  exact fst.append (one _) (ahead _ _)

theorem Legal.different {u : Placed} (h : t.Legal g m S) : t.stop ≠ u.start := by
  intro e
  have eq := congrArg Prod.fst e
  have := h.low
  simp only [start,stop] at eq
  omega

end Placed
variable {g m : ℕ} {ts : List Placed} {S : Set Rail}

theorem Parked.no_start (h : Parked g m S ts) {t : Placed} (ht : t ∈ ts)
    {a : Cell} (m : a ∈ contents ts) : a.2 ≠ t.start := by
  intro e
  have := (h.clear _ ht _ m).1 (congrArg Prod.snd e)
  rw [e] at this
  exact (by decide : ¬ (0:ℤ) ≤ -1) this

theorem Parked.no_stop (h : Parked g m S ts) {t : Placed} (ht : t ∈ ts)
    {a : Cell} (m : a ∈ contents ts) : a.2 ≠ t.stop := by
  intro e
  have := (h.clear _ ht _ m).2 (congrArg Prod.snd e)
  rw [e] at this
  simp [Placed.stop] at this

theorem Parked.padded_single (h : Parked g m S ts) {t : Placed} (ht : t ∈ ts)
    (piece : Single t.piece) : Single t.padded := by
  have start : Single [(P,t.start)] := by simp [Single]
  have stop : Single [(P,t.stop)] := by simp [Single]
  have mem {a : Cell} (m : a ∈ t.piece) : a ∈ contents ts := List.mem_flatMap.mpr ⟨t,ht,m⟩
  refine (start.join piece ?_).join stop ?_
  · intro x hx y hy
    obtain rfl := List.mem_singleton.mp hx
    exact Ne.symm (h.no_start ht (mem hy))
  · intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    rcases List.mem_append.mp hx with left|mid
    · obtain rfl := List.mem_singleton.mp left
      exact Ne.symm (h.legal _ ht).different
    · exact h.no_stop ht (mem mid)

end CubicHP.Build
