module

public import FccHP.TurnWindow

/-! Local pairing of actual turns. The skew case has an intrinsic
matching by distance one of midpoints. The aligned case can have a
one-step ambiguity at an open end. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {x y d v p a : Site} {l u i j r : ℤ}

theorem AxialTurn.index (g : f.AxialTurn (onRow x v i) v) :
    f.TurnAt x v i ∨ f.TurnAt x v (i-1) := by
  unfold TurnAt
  rw [onRow.next,sub_add_cancel,onRow.prev]
  exact g.imp_right PPBond.symm

theorem AxialTurn.neg (g : f.AxialTurn x (-v)) : f.AxialTurn x v := by
  unfold AxialTurn at *
  rwa [sub_neg_eq_add,← sub_eq_add_neg,or_comm] at g

theorem TurnAt.separate (axis : v ∈ dirs) (h : f.TurnAt x v i) (g : f.TurnAt x v j)
    (near : -1 ≤ i-j ∧ i-j ≤ 1) : i = j := by
  have free {b : ℤ} (h1 : f.TurnAt x v b) (h2 : f.TurnAt x v (b+1)) : False := by
    have := onRow.injective axis (PPBond.unique (PPBond.symm h1) h2)
    omega
  rcases (show i = j ∨ i = j+1 ∨ j = i+1 by omega) with e|e|e
  · exact e
  · rw [e] at h; exact (free g h).elim
  · rw [e] at g; exact (free h g).elim

/-- Difference of physical midpoints equals the difference at the
two first endpoints, since both bonds have axial increment two. -/
def PairedTurn (f : Fold w) (x y v : Site) (i j : ℤ) :=
  f.TurnAt x v i ∧ f.TurnAt y v j ∧
    -1 ≤ dot y v-dot x v+2*(j-i) ∧ dot y v-dot x v+2*(j-i) ≤ 1

theorem PairedTurn.rev (h : f.PairedTurn x y v i j) : f.PairedTurn y x v j i :=
  ⟨h.2.1,h.1,by have := h.2.2; omega⟩

theorem PairedTurn.unique (axis : v ∈ dirs) (g : f.PairedTurn x y v i j)
    (h : f.PairedTurn x y v i r) : j = r :=
  TurnAt.separate axis g.2.1 h.2.1 (by have := g.2.2; have := h.2.2; omega)

namespace Cut
variable (c : f.Cut L R T x y d v p a l u)
include c

theorem straight (aligned : dot y v = dot x v) (lo : l ≤ i) (hi : i < u)
    (turn : f.TurnAt x v i) :
    f.TurnAt y v i ∨ f.TurnAt y v (i-1) := by
  apply AxialTurn.index
  apply (c.high _ lo hi.le).straight c.scale c.frame (c.low _ lo hi.le).1 (onRow.adj c.edge v i)
  · rw [onRow.project c.frame.axis,onRow.project c.frame.axis,aligned]
  · exact .inl (by rw [← onRow.next]; exact turn)

theorem skew (offset : dot y v ≠ dot x v) (lo : l ≤ i) (hi : i < u)
    (turn : f.TurnAt x v i) : ∃! j, f.PairedTurn x y v i j := by
  have e := AtGate.displacement c.scale c.frame (c.low _ lo hi.le).1 (c.high _ lo hi.le).1
    (onRow.adj c.edge v i)
  rw [onRow.project c.frame.axis,onRow.project c.frame.axis] at e
  suffices ∃ j, f.PairedTurn x y v i j by
    obtain ⟨j,h⟩ := this
    exact ⟨j,h,fun _ g => PairedTurn.unique c.frame.axis g h⟩
  rcases (show dot y v = dot x v+1 ∨ dot y v = dot x v-1 by omega) with pos|neg
  · have g := (c.high _ lo hi.le).skew c.scale c.frame (c.low _ lo hi.le).1
      (onRow.adj c.edge v i) (by rw [onRow.project c.frame.axis,onRow.project c.frame.axis]; omega)
      (by rw [← onRow.next]; exact turn)
    rcases g.index with h|h
    · exact ⟨i,turn,h,by omega⟩
    · exact ⟨i-1,turn,h,by omega⟩
  · have lo' : l ≤ i+1 := by omega
    have hi' : i+1 ≤ u := by omega
    have mid : dot (onRow y v (i+1)) (-v) = dot (onRow x v (i+1)) (-v)+1 := by
      rw [dot_comm _ (-v),dot_neg,dot_comm v,dot_comm _ (-v),dot_neg,dot_comm v,
        onRow.project c.frame.axis,onRow.project c.frame.axis]
      omega
    have g := (c.high _ lo' hi').skew c.scale c.frame.reverse (c.low _ lo' hi').1
      (onRow.adj c.edge v (i+1)) mid
      (by rw [← sub_eq_add_neg,← onRow.prev,add_sub_cancel_right]; exact PPBond.symm turn)
    rcases g.neg.index with h|h
    · exact ⟨i+1,turn,h,by omega⟩
    · exact ⟨i+1-1,turn,h,by omega⟩

end Cut
end FccHP.Fold
