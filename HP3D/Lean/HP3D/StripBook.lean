module

public import HP3D.StripChain

/-! All physical hypotheses on the whole list follow from local checks on each pair and on consecutive pairs. Only the amount and the word must be passed to the coverage proof. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
namespace Move

variable {a : Gaps} {l : List Pair} {D N v : ℕ}

theorem Valid.sectionCost (h : Valid D l) (e : l ≠ []) (z : ℤ) :
    Ticket.SideCost D (book l) z := by
  cases l with
  | nil => contradiction
  | cons b l =>
    obtain ⟨p,g,_,_⟩ := chain h
    have w := p.path z
    rw [g.start,g.finish] at w
    obtain ⟨A,x,y⟩ := w.settle
    refine ⟨p.a,p.exit,p.k,A,g.word.symm,by rw [← g.levels]; exact x,?_,?_⟩
    · rw [book,List.length_map]
      have := g.cost
      omega
    rw [← g.amount,amount,← g.levels]
    exact Nat.add_le_add y g.last

theorem Valid.supply (h : Valid D l) : Ticket.Supply D (book l) := by
  constructor
  · intro t e
    obtain ⟨p,u,rfl⟩ := List.mem_map.mp e
    exact (h.1 p u).1
  intro p u q e ne
  have t : u <:+: l.map ticket := ⟨p,q,e.symm⟩
  obtain ⟨s,g,rfl⟩ := List.infix_map_iff.mp t
  have ok : Valid D s := ⟨fun x b => h.1 x (g.subset b),h.2.infix g⟩
  exact ok.sectionCost (by rintro rfl; exact ne rfl)

theorem Valid.offer (h : Valid D l) (c : v ≤ Ticket.income (book l))
    (w : ∃ x y, a=x++Ticket.read (book l)++y) : Ticket.Offered D a v :=
  ⟨_,h.supply,c,w⟩

theorem Valid.bound (h : Valid D l) (b : D ≤ N)
    (w : ∃ x y, a=x++Ticket.read (book l)++y) :
    Ticket.income (book l) + 2*positives a ≤
      2*HP3D.value N a + 2*a.length + 2226 + 212*D :=
  (h.offer le_rfl w).bound b

end Move
end

end HP3D.Profile.Runs.Strip
