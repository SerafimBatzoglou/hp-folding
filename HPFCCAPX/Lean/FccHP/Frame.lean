module

public import FccHP.Types

/-! An FCC frame without fixing the ambient permutation or reflection.
In the example d=(1,1,0), v=(1,-1,0), the two advancing steps are
p=(1,0,1) and q=(1,0,-1). The frame can point to either side. -/
@[expose] public section
namespace FccHP

structure Frame (d v p q : Site) : Prop where
  normal : d ∈ dirs
  axis : v ∈ dirs
  up : p ∈ dirs
  down : q ∈ dirs
  up' : p-v ∈ dirs
  down' : q-v ∈ dirs
  sum : p+q = d+v
  separate : ¬ Touch p q
  orth : ¬ Touch d v
  orth' : ¬ Touch d (-v)

namespace Frame
variable {d v p q : Site}

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 3000000 in
theorem exists_frame (h : d ∈ dirs) : ∃ v p q, Frame d v p q := by
  have table : ∀ n ∈ dirs, ∃ l ∈ dirs, ∃ a ∈ dirs, ∃ b ∈ dirs,
      ¬ Touch n l ∧ ¬ Touch n (-l) ∧ a+b = n+l ∧ a-l ∈ dirs ∧ b-l ∈ dirs ∧
      ¬ Touch a b := by decide +kernel
  obtain ⟨l,hl,a,ha,b,hb,r,s,e,i,j,k⟩ := table d h
  exact ⟨l,a,b,h,hl,ha,hb,i,j,e,k,r,s⟩

theorem exchange (b : Frame d v p q) : Frame d v q p :=
  ⟨b.normal,b.axis,b.down,b.up,b.down',b.up',(add_comm q p).trans b.sum,
    fun h => b.separate (h.elim (fun e => .inl e.symm) (fun a => .inr (adj_symm a))),
    b.orth,b.orth'⟩

theorem reverse (b : Frame d v p q) : Frame d (-v) (p-v) (q-v) := by
  refine ⟨b.normal,dir_neg b.axis,b.up',b.down',?_,?_,?_,?_,b.orth',?_⟩
  · simpa using b.up
  · simpa using b.down
  · rw [show p-v+(q-v) = p+q-v-v by abel,b.sum]
    abel
  · rw [touch_sub]; exact b.separate
  · simpa using b.orth

theorem shifted (b : Frame d v p q) : p-d ∈ dirs := by
  rw [show p-d = -(q-v) by
    rw [show d = p+q-v from by rw [b.sum,add_sub_cancel_right]]
    abel]
  exact dir_neg b.down'

theorem opposite (b : Frame d v p q) : p-(d+v) ∈ dirs := by
  rw [← b.sum, show p-(p+q) = -q by abel]
  exact dir_neg b.down

theorem between (b : Frame d v p q) (x : Site) :
    x+p ∈ common x (x+d) ∧ x+p ∈ common (x+v) (x+v+d) := by
  simp only [mem_common, Adj, add_sub_cancel_left]
  rw [show x+p-(x+d) = p-d by abel, show x+p-(x+v) = p-v by abel,
    show x+p-(x+v+d) = p-(d+v) by abel]
  exact ⟨⟨b.up,b.shifted⟩,b.up',b.opposite⟩

theorem upper (b : Frame d v p q) (x : Site) :
    Tet x (x+d) (x+p) (x+p-v) := by
  refine ⟨adj_add b.normal x,adj_add b.up x,?_,?_,?_,?_⟩
  · rw [show x+p-v = x+(p-v) by abel]
    exact adj_add b.up' x
  · exact (mem_common.mp (b.between x).1).2
  · rw [show x+p-v = x+(p-v) by abel]
    exact (mem_common.mp (b.reverse.between x).1).2
  · simpa only [sub_eq_add_neg] using adj_add (dir_neg b.axis) (x+p)

theorem outer (b : Frame d v p q) (x : Site) :
    Tet (x+p) (x+d) (x+v+d) (x+p+d) := by
  obtain ⟨l,r⟩ := b.between x
  exact ⟨adj_symm (mem_common.mp l).2,adj_symm (mem_common.mp r).2,adj_add b.normal _,
    (adj_translate d _ _).mpr (adj_add b.axis x),
    (adj_translate d _ _).mpr (adj_add b.up x),
    (adj_translate d _ _).mpr (mem_common.mp r).1⟩

theorem inner (b : Frame d v p q) (x : Site) :
    Tet (x+p) x (x+v) (x+p-d) := by
  obtain ⟨l,r⟩ := b.between x
  refine ⟨adj_symm (mem_common.mp l).1,adj_symm (mem_common.mp r).1,
    ?_,adj_add b.axis x,?_,?_⟩
  · simpa only [sub_eq_add_neg] using adj_add (dir_neg b.normal) (x+p)
  · rw [show x+p-d = x+(p-d) by abel]
    exact adj_add b.shifted x
  · change x+p-d-(x+v) ∈ dirs
    rw [show x+p-d-(x+v) = p-(d+v) by abel]
    exact b.opposite

end Frame
end FccHP
