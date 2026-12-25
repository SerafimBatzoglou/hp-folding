module

public import CubicHP.Stack

/-! Lift a consecutive string of ordinary bridges from the binary word
    to physical layer traversals in an arbitrary walk. -/
@[expose] public section
namespace CubicHP

/-- One directed word passage between triple slabs. The initial index
    is the departing terminal and the final index is the arriving one.
    No geometry occurs in this definition. -/
inductive Reading {w : Word} : Idx w → ℕ → Idx w → Prop
  | arrive {i p q r j k} (gap : Bridge i p q r j) (a : Along j k)
      (m : Middle k) : Reading i 0 j
  | dimer {i p q r j k z d} (gap : Bridge i p q r j)
      (a : Along j k) (term : Terminal k) (rest : Reading k d z) :
      Reading i (d+1) z

def hop (x n : Site) := x+n+n+n+n

theorem hop_step {x n : Site} (u : n ∈ dirs) : hop x n ∈ box 4 x := by
  have a (y : Site) := adj_box (adj_add u y)
  have b := box_add (a x) (a (x+n))
  have c := box_add b (a (x+n+n))
  have d := box_add c (a (x+n+n+n))
  exact d

namespace Fold

variable {w : Word} {f : Fold w} {x n : Site} {i j : Idx w} {d a b : ℕ}

theorem Ready.near (h : f.Ready a x) {y : Site} {r : ℕ} (m : y ∈ box r x)
    (le : r+b ≤ a := by omega) : f.Ready b y := by
  refine ⟨fun z hz => h.clean z (box_mono (box_add m hz) le),?_⟩
  exact fun k hk u => h.joins _ hk (box_mono (box_add m u) le)

theorem gap_hop {p q r : Idx w} (s : Syntax w) (gap : Bridge i p q r j)
    (face : f.Face (f.pos i) n) (clean : f.Ready 4 (f.pos i)) :
    f.pos j = hop (f.pos i) n ∧ f.Face (f.pos j) (-n) := by
  obtain ⟨e₁,e₂,e₃,e₄,back⟩ := gap.straight s face clean
  exact ⟨by rw [e₄,e₃,e₂,e₁]; rfl,back⟩

/-- Actual covalent dimer at these two positions. -/
def Paired (f : Fold w) (x y : Site) :=
  ∃ i j, Terminal i ∧ Terminal j ∧ Along i j ∧ f.pos i = x ∧ f.pos j = y

theorem Paired.flip {y : Site} (h : f.Paired x y) : f.Paired y x := by
  obtain ⟨i,j,a,b,c,d,e⟩ := h
  exact ⟨j,i,b,a,along_symm c,e,d⟩

theorem Paired.unique {y z : Site} (h : f.Paired x y) (g : f.Paired x z) : y = z := by
  obtain ⟨i,j,a,b,c,rfl,rfl⟩ := h
  obtain ⟨k,l,_,t,d,e,rfl⟩ := g
  obtain rfl := f.unique e
  exact congrArg f.pos (a.unique_H c d b.1 t.1)

/-- Each constructor records physical positions, including the two
    surfaces used by a crossing or the displaced lane used by a reflection. -/
inductive Motion (f : Fold w) : Site → Site → ℕ → Site → Site → Prop
  | arrive {x n : Site} (triple : f.Three (hop x n) (-n)) : Motion f x n 0 (hop x n) n
  | pass {x n : Site} {d : ℕ} {z u : Site} (layer : f.Two (hop x n) (-n))
      (bond : f.Paired (hop x n) (hop x n+n))
      (rest : Motion f (hop x n + n) n d z u) :
      Motion f x n (d+1) z u
  | turn {x n t : Site} {d : ℕ} {z u : Site} (layer : f.Two (hop x n) (-n))
      (side : Across n t) (bond : f.Paired (hop x n) (hop x n+t))
      (rest : Motion f (hop x n + t) (-n) d z u) :
      Motion f x n (d+1) z u

theorem Motion.end_face {z u : Site} (p : f.Motion x n d z u) : f.Three z (-u) := by
  induction p with
  | arrive h => exact h
  | pass _ _ _ h | turn _ _ _ _ h => exact h

theorem Motion.of_reading (s : Syntax w) (h : Reading i d j)
    (face : f.Face (f.pos i) n) (clean : f.Ready (5*d+8) (f.pos i)) :
    ∃ u, f.Motion (f.pos i) n d (f.pos j) u := by
  induction h generalizing n with
  | @arrive i p q r j k gap a m =>
    obtain ⟨e,g⟩ := gap_hop s gap face clean.weaken
    have c : f.Ready 4 (f.pos j) := by rw [e]; exact clean.near (hop_step face.unit)
    rcases g.slab s c.clean with two|three
    · obtain ⟨t,l,u,v⟩ := two.dimer s c.clean.weaken
      have eq := t.unique_H a u m.1 v.1
      exact (v.not_middle (eq ▸ m)).elim
    · rw [e] at three ⊢
      exact ⟨_,.arrive three⟩
  | @dimer i p q r j k z d gap a term rest ih =>
    obtain ⟨e,g⟩ := gap_hop s gap face clean.weaken
    have c : f.Ready (5*d+9) (f.pos j) := by rw [e]; exact clean.near (hop_step face.unit)
    have ck : f.Ready (5*d+8) (f.pos k) := c.near (adj_box (f.adj_of_along a))
    rcases g.slab s c.clean.weaken with two|three
    · have choice := two.passage s c.clean.weaken a term.1
      have tj := g.terminal s (c.clean.here g.occ)
      rw [e] at two
      rcases choice with ⟨ek,bk⟩|⟨t,tr,ek,bk⟩
      · rw [neg_neg,e] at ek
        rw [neg_neg] at bk
        obtain ⟨u,pth⟩ := ih bk.1 ck
        rw [ek] at pth
        exact ⟨_,.pass two ⟨j,k,tj,term,a,e,ek⟩ pth⟩
      · obtain ⟨u,pth⟩ := ih bk.1 ck
        rw [ek,e] at pth
        have b := tr.neg
        rw [neg_neg] at b
        exact ⟨_,.turn two b ⟨j,k,tj,term,a,e,ek.trans (congrArg (·+t) e)⟩ pth⟩
    · obtain ⟨t,l,_,u,_,_,m,_⟩ := three.triple s c.clean.weaken
      have eq := t.unique_H a u term.1 m.1
      exact (term.not_middle (eq.symm ▸ m)).elim

end Fold
end CubicHP
