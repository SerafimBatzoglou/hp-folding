module

public import TriAPX.MoveBits

/-! Adapted from the pinned CubicHP.TranslateWalk for triangular steps.
The list of unit steps reconstructs every site up to a common translation. -/
@[expose] public section
namespace TriAPX.Binary

open CubicHP.BinarySource
variable {w : Word} (f : Fold w)

def delta (i : Fin (w.length-1)) : Site :=
  f.pos ⟨i.val+1, by omega⟩ - f.pos ⟨i.val,by omega⟩
def moves := List.ofFn (delta f)
def encode := pack (moves f)

theorem legal (u : Site) (h : u ∈ moves f) : u ∈ dirs := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact f.step ⟨i.val,by omega⟩ ⟨i.val+1,by omega⟩ rfl

theorem parsed : parse (encode f) = some (moves f) := roundtrip _ (legal f)

theorem size : (encode f).length = 3*(w.length-1) := by
  simp [encode,length_pack,moves]

def origin := if e : 0 < w.length then f.pos ⟨0,e⟩ else 0
def coordinate (ds : List Site) (k : ℕ) : Site := (ds.take k).sum
def coords (w : Word) (ds : List Site) (i : Idx w) := coordinate ds i.val

theorem shifted (i : Idx w) : coords w (moves f) i = f.pos i - origin f := by
  obtain ⟨k,h⟩ := i
  induction k with
  | zero => simp [coords,coordinate,origin,h]
  | succ k ih =>
    have h' : k < (moves f).length := by simp [moves]; omega
    change ((moves f).take (k+1)).sum = _
    rw [← List.take_append_getElem h',List.sum_append,List.sum_singleton]
    have eq := ih (by omega)
    unfold coords coordinate at eq
    rw [eq]
    simp only [moves,List.getElem_ofFn,delta]
    abel

theorem unique : Function.Injective (coords w (moves f)) := by
  intro i j e
  rw [shifted,shifted] at e
  exact f.avoid (sub_left_inj.mp e)

theorem adj (i j : Idx w) :
    Adj (coords w (moves f) i) (coords w (moves f) j) ↔ Adj (f.pos i) (f.pos j) := by
  simp only [Adj,shifted,sub_sub_sub_cancel_right]

end TriAPX.Binary
