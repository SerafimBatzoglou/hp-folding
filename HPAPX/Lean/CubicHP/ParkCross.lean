module

public import CubicHP.TileLocation

/-! Prepare all three strands of a matched cross for exterior routing. -/
@[expose] public section
namespace CubicHP.Build
open Spell

def tripleGroup (r u : Crew) (n : List ℕ) (p : Trio) (A D S : Strand) : List Placed :=
  [⟨A,p.ab,r.ab,u.ab,finish 0 n⟩,⟨D,p.bc,r.bc,u.bc,finish 0 n⟩,
    ⟨S,p.ac,r.enter,u.leave,finish 0 n⟩]

theorem triple_contents (r u : Crew) (n : List ℕ) (p : Trio) (A D S : Strand) :
    contents (tripleGroup r u n p A D S) = p.all := by
  simp [contents,tripleGroup,Trio.all]

variable {g M w : ℕ} {u : Crew} {p : Trio} {A D S : Strand} {e : Fin g}

theorem idle_even (M w : ℕ) : span (idle M w).gates % 2 = 0 := by
  apply even_span
  intro i h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  exact schedule_even t ht

theorem park_cross (inst : Installed (base e) 0 (leaves (base e)) u
    A.gates D.gates (idle M w).gates S.gates p)
    (colA : A.white = false) (colD : D.white = false) (colS : S.white = false) :
    Parked g (K w*M) {a | a ∈ (leaves (base e)).rails (base e)}
      (tripleGroup (leaves (base e)) u (idle M w).gates p A D S) := by
  let r := leaves (base e)
  let n := (idle M w).gates
  have dis := leaves_distinct (base e)
  have dis' := inst.distinct dis
  have len := (idle_rated M w).bounds.2.2
  have ev := idle_even M w
  have sub {a : Rail} (h : a ∈ r.arms) : a ∈ r.rails (base e) := List.mem_cons_of_mem _ h
  have bd {a : Rail} (h : a ∈ r.arms) : Bound g a :=
    base_bound (e := e) (by rw [tile_split]; exact List.mem_append_left _ (sub h))
  have leg (t : Strand) (q : Piece) (a b : Rail) (tr : Trace q (core t.gates) (0,a) (finish 0 n,b))
      (x : a ∈ r.arms) (y : b ∈ u.arms) (c : t.white = false) :
      Placed.Legal g (K w*M) {a | a ∈ r.rails (base e)} ⟨t,q,a,b,finish 0 n⟩ := by
    have z := inst.perm.mem_iff.mp y
    refine ⟨tr,sub x,sub z,?_,?_,?_,c.symm ▸ leaf_color x,c.symm ▸ leaf_color z,bd x,bd z⟩
    all_goals dsimp only [n,finish]; omega
  constructor
  · intro t ht
    simp only [tripleGroup,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · exact leg _ _ _ _ inst.ab (by simp [Crew.arms,r]) (by simp [Crew.arms]) colA
    · exact leg _ _ _ _ inst.bc (by simp [Crew.arms,r]) (by simp [Crew.arms]) colD
    · exact leg _ _ _ _ inst.ac (by simp [Crew.arms,r]) (by simp [Crew.arms]) colS
  · rw [triple_contents]
    exact inst.single dis
  · exact (Crew.input_split dis).1
  · exact (Crew.output_split dis').1
  · rw [triple_contents]
    rintro ⟨l,x,a⟩ m
    obtain ⟨rail,lo,hi⟩ := inst.range m
    unfold finish at hi
    exact ⟨rail,by dsimp; omega,by dsimp; omega⟩
  · rw [triple_contents]
    intro t ht
    rintro ⟨l,x,a⟩ m
    have ⟨left,right⟩ := inst.clear dis m
    simp only [tripleGroup,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl <;>
      exact ⟨fun eq => left (by rw [show a = _ from eq]; simp [Crew.inputs]),
        fun eq => right (by rw [show a = _ from eq]; simp [Crew.outputs])⟩

end CubicHP.Build
