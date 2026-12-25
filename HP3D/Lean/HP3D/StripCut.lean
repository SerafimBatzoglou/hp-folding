module

public import HP3D.StripTickets

/-! Find a cut between paired moves with a uniform bound on the dropped payments, even for a list of variable-height triples. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Ticket

theorem middle (l : Book) (e : 80 ≤ l.length) :
    ∃ a w b : Book, l = a++w++b ∧ w.length=5 ∧ a≠[] ∧ b≠[] ∧
      levels a ≤ levels b+40 ∧ levels b ≤ levels a+40 := by
  have t := bounds l
  obtain ⟨a,c,z,h,g⟩ := split l (levels l/2) (by omega)
  have y : levels l=levels a+levels c := by rw [z,levels_append]
  have v := bounds c
  have s : 5 < c.length := by omega
  let b := c.drop 5
  let w := c.take 5
  have p : w++b=c := List.take_append_drop 5 c
  have i : levels c=levels w+levels b := by rw [← levels_append,p]
  have j : w.length=5 := by unfold w; rw [List.length_take]; omega
  have o := bounds w
  refine ⟨a,w,b,by rw [List.append_assoc,p,z],j,?_,?_,by omega,by omega⟩
  · intro m
    rw [m,show levels [] = 0 from rfl] at h
    omega
  intro m
  have q : b.length=c.length-5 := List.length_drop
  rw [m,List.length_nil] at q
  omega

theorem select (l : Book) (e : 213 ≤ l.length) :
    ∃ p a w b q : Book, l = p++(a++w++b)++q ∧
      p.length=66 ∧ q.length=67 ∧ w.length=5 ∧ a≠[] ∧ b≠[] ∧
      levels a ≤ levels b+40 ∧ levels b ≤ levels a+40 := by
  let t := l.drop 66
  have h : t.length=l.length-66 := List.length_drop
  let u := t.take (t.length-67)
  have i : u.length=t.length-67 := by unfold u; rw [List.length_take]; omega
  obtain ⟨a,w,b,f,g,j,k,d,y⟩ := middle u (by omega)
  refine ⟨l.take 66,a,w,b,t.drop (t.length-67),?_,?_,?_,g,j,k,d,y⟩
  · rw [← f,List.append_assoc,List.take_append_drop,List.take_append_drop]
  · rw [List.length_take]; omega
  rw [List.length_drop]; omega

theorem loss {p a w b q : Book} {D : ℕ}
    (h : ∀ t ∈ p++(a++w++b)++q, t.amount ≤ D)
    (u : p.length=66) (v : q.length=67) (y : w.length=5) :
    income (p++(a++w++b)++q) ≤ income a + income b + 138*D := by
  have r : income (p++w++q) ≤ D*(p++w++q).length := by
    apply limit
    intro t e
    apply h
    simp only [List.mem_append] at e ⊢
    tauto
  simp only [List.length_append,u,v,y,income_append] at r ⊢
  omega

end Ticket

end HP3D.Profile.Runs.Strip
