module

public import CubicHP.ArmOrder

/-! The two arms and the open horizontal span between their tops.
    The left arm and the span are traversed in reverse. -/
@[expose] public section
namespace CubicHP.Build

namespace Arm
structure Pair (r l : Arm) : Prop where
  out : r.Valid
  inn : l.Valid
  pos : r.right = true
  neg : l.right = false
  shelf : l.shelf = r.shelf
  top : l.top = r.top
  z : l.z = r.z

def span (r l : Arm) : Piece :=
  segment (fun i => (i,r.top,r.z)) (-l.depth+1) (r.depth-1)
def bridge (r l : Arm) := r.path ++ (r.span l).reverse ++ l.path.reverse

variable {r l : Arm}
namespace Pair
theorem room (p : r.Pair l) : -l.depth+1 ≤ r.depth-1 := by
  have := lt_trans p.out.pos p.out.room
  have := lt_trans p.inn.pos p.inn.room
  omega

theorem length (p : r.Pair l) : ((r.bridge l).length : ℤ) =
    2*r.depth + 2*l.depth - r.start - l.start + 2*r.top - r.rail.1 - l.rail.1 +
      2*r.z - r.rail.2 - l.rail.2 - 1 := by
  simp only [bridge,List.length_append,List.length_reverse,Nat.cast_add,span]
  rw [p.out.len,p.inn.len,segment_length p.room,p.top,p.z]
  omega

theorem polar (p : r.Pair l) : Polar (r.bridge l) r.first l.first := by
  have mid : Polar (r.span l) (-l.depth+1,r.top,r.z) (r.depth-1,r.top,r.z) :=
    segment_polar (fun i => ahead i _) p.room
  refine (p.out.polar.append mid.rev ?_).append p.inn.polar.rev ?_
  · simp only [last,x,p.pos,↓reduceIte]
    simpa only [sub_add_cancel] using adj_symm (ahead (r.depth-1) (r.top,r.z))
  · simp only [last,x,p.neg,p.top,p.z,Bool.false_eq_true,↓reduceIte]
    exact adj_symm (ahead _ _)

theorem link (p : r.Pair l) :
    Connect (r.bridge l) (List.replicate (r.bridge l).length Letter.P) r.foot l.foot :=
  ⟨_,_,p.polar,r.along r.start,adj_symm (l.along l.start)⟩

theorem on_span {a : Cell} (h : a ∈ r.span l) :
    -l.depth < a.2.1 ∧ a.2.1 < r.depth ∧ a.2.2 = (r.top,r.z) := by
  obtain ⟨i,lo,hi,e⟩ := segment_mem h
  rw [e]
  exact ⟨lo,show i < r.depth by omega,rfl⟩

theorem single (p : r.Pair l) : Single (r.bridge l) := by
  have s : Single (r.span l) := segment_single (fun _ _ e => congrArg Prod.fst e) _ _
  refine (p.out.single.join (s.perm (List.reverse_perm _).symm) ?_).join
    (p.inn.single.perm (List.reverse_perm _).symm) ?_
  · intro i hi j hj e
    obtain ⟨_,x,y⟩ := on_span (List.mem_reverse.mp hj)
    rw [← e] at x y
    have z := (p.out.above hi (by rw [y]; exact p.out.high)).1
    simp only [Arm.x,p.pos,↓reduceIte] at z
    omega
  · intro i hi j hj
    have m := List.mem_reverse.mp hj
    rcases List.mem_append.mp hi with h|h
    · exact opposite p.out p.inn (by simp [p.pos,p.neg]) h m
    · intro e
      obtain ⟨x,_,y⟩ := on_span (List.mem_reverse.mp h)
      rw [e] at x y
      have z := (p.inn.above m (by rw [p.shelf,y]; exact p.out.high)).1
      simp only [Arm.x,p.neg,Bool.false_eq_true,↓reduceIte] at z
      omega
end Pair
end Arm

end CubicHP.Build
