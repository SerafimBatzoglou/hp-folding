module

public import CubicHP.Boxes
public import CubicHP.Runs

/-! Propagating exposed faces directly from private missing neighbors.
    No connected-component or global slab hypotheses. -/
@[expose] public section
namespace CubicHP
open Letter

/-- A transverse unit displacement relative to the normal n. -/
structure Across (n t : Site) : Prop where
  unit : t ∈ dirs
  ne : t ≠ n
  opp : t ≠ -n

theorem Across.symm {n t : Site} (a : Across n t) (hn : n ∈ dirs) : Across t n :=
  ⟨hn,a.ne.symm,fun e => a.opp (by rw [e,neg_neg])⟩

namespace Fold
variable {w : Word} {i j : Idx w} {f : Fold w} {x y n t : Site}

structure Face (f : Fold w) (x n : Site) : Prop where
  occ : f.Occupied x
  unit : n ∈ dirs
  gap : ¬ f.Occupied (x+n)

theorem occupied_pos : f.Occupied (f.pos i) ↔ i ∈ hs w := by
  constructor
  · rintro ⟨j,hj,e⟩
    exact (f.unique e) ▸ hj
  · exact fun h => ⟨i,h,rfl⟩

theorem sat_pos (h : f.Saturated (f.pos i)) : (f.mates i).card = 4 := by
  obtain ⟨j,_,e,d⟩ := h
  exact (f.unique e) ▸ d

theorem Face.private (a : f.Face (f.pos i) n) (s : Syntax w)
    (h : f.Saturated (f.pos i)) :
    ∃ p, w.get p = P ∧ Along i p ∧ f.pos p = f.pos i+n :=
  f.private_neighbor s.capped (occupied_pos.mp a.occ) (sat_pos h)
    (adj_add a.unit _) a.gap

theorem Face.terminal (a : f.Face (f.pos i) n) (s : Syntax w)
    (h : f.Saturated (f.pos i)) : Terminal i := by
  obtain ⟨p,hp,ip,_⟩ := a.private s h
  exact ⟨occupied_pos.mp a.occ,p,ip,hp⟩

theorem terminal_face (f : Fold w) (h : Terminal i) :
    ∃ n, f.Face (f.pos i) n := by
  obtain ⟨hi,p,ip,hp⟩ := h
  refine ⟨f.pos p-f.pos i,occupied_pos.mpr hi,f.adj_of_along ip,?_⟩
  rw [add_sub_cancel,occupied_pos,mem_hs,hp]
  decide

/-- A saturated H cannot have two exposed directions. -/
theorem Face.unique (a : f.Face x n) (b : f.Face x t) (s : Syntax w)
    (h : f.Saturated x) : n = t := by
  obtain ⟨i,hi,rfl,_⟩ := id h
  obtain ⟨p,hp,ip,ep⟩ := a.private s h
  obtain ⟨j,hj,ij,ej⟩ := b.private s h
  obtain rfl := s.unique_P hi ip hp ij hj
  exact add_left_cancel (ep.symm.trans ej)

theorem Face.other (a : f.Face x n) (s : Syntax w) (h : f.Saturated x)
    (ht : t ∈ dirs) (ne : t ≠ n) : f.Occupied (x+t) := by
  by_contra no
  exact ne (a.unique ⟨a.occ,ht,no⟩ s h).symm

/-- Two occupied directions force their common far corner. -/
theorem corner (s : Syntax w) (hn : n ∈ dirs) (ht : t ∈ dirs) (ne : t ≠ n)
    (a : f.Saturated (x+n)) (b : f.Saturated (x+t)) : f.Occupied (x+n+t) := by
  apply f.fill s.capped s.priv a b (fun e => ne (add_left_cancel e.symm)) (adj_add ht _)
  rw [add_right_comm]
  exact adj_add hn _

/-- Shift a face one transverse step, shrinking the clean radius by two. -/
theorem Face.shift (a : f.Face x n) (s : Syntax w) (cl : f.Clean 2 x)
    (tr : Across n t) : f.Face (x+t) n := by
  have sat := cl.here a.occ
  refine ⟨a.other s sat tr.unit tr.ne,a.unit,?_⟩
  intro o
  have c : f.Clean 1 (x+t) := cl.move tr.unit
  have d : f.Clean 0 (x+t+n) := c.move a.unit
  apply a.gap
  apply f.fill s.capped s.priv sat (d.here o) _ (adj_add a.unit _)
  · rw [add_right_comm]
    exact adj_symm (adj_add tr.unit _)
  · intro e
    apply tr.opp
    apply eq_neg_of_add_eq_zero_left
    exact add_left_cancel (a := x) (by rw [← add_assoc, ← e, add_zero])

theorem Clean.weaken {r q : ℕ} (h : f.Clean r x) (le : q ≤ r := by omega) :
    f.Clean q x := fun y hy => h y (box_mono hy le)

/-- A middle has all six neighbors. -/
theorem middle_full (s : Syntax w) (m : Middle i) (sat : f.Saturated (f.pos i))
    (hn : n ∈ dirs) : f.Occupied (f.pos i+n) := by
  by_contra bad
  have a : f.Face (f.pos i) n := ⟨occupied_pos.mpr m.1,hn,bad⟩
  exact (a.terminal s sat).not_middle m

/-- If a terminal neighbors a middle, it points directly away from it. -/
theorem middle_normal (s : Syntax w) (m : Middle i) (cl : f.Clean 3 (f.pos i))
    (ht : t ∈ dirs) (a : f.Face (f.pos i+t) n) : n = t := by
  by_contra ne
  have opp : -t ≠ -n := fun e => ne (neg_injective e).symm
  have back : -t ≠ n := by
    intro eq
    apply a.gap
    rw [← eq,add_neg_cancel_right]
    exact occupied_pos.mpr m.1
  have b := a.shift s (cl.move ht) ⟨dir_neg ht,back,opp⟩
  rw [add_neg_cancel_right] at b
  exact (b.terminal s (cl.here b.occ)).not_middle m

end Fold
end CubicHP
