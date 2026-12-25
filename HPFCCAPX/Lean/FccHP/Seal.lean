module

public import FccHP.Patch

/-! Mixed edges cannot escape an axial row through the back of a face. -/
@[expose] public section
namespace FccHP
variable {x y d v p q : Site} {w : Word}

theorem Frame.pairs (b : Frame d v p q) (x : Site) :
    Other x (x+d) (x+p) (x+p-v) (x+q) (x+q-v) := by
  have n : ¬ Touch (x+p) (x+q) := fun h => b.separate ((touch_shift x p q).mp h)
  refine ⟨b.upper x,b.exchange.upper x, fun e => n (Or.inl e),?_,?_,?_⟩
  · intro e
    exact n (Or.inr (e.symm ▸ (b.upper x).ab))
  · intro e
    exact n (Or.inr (e ▸ adj_symm (b.exchange.upper x).ab))
  · intro e
    exact n (Or.inl (sub_left_inj.mp e))

/-- Every common neighbor sees one of the two axial translates of the pair. -/
theorem Frame.guard (b : Frame d v p q) {t : Site} (c : t ∈ common x (x+d)) :
    ∃ u, (u = v ∨ u = -v) ∧ t ∈ common (x+u) (x+u+d) := by
  rcases (b.pairs x).cases c with rfl|rfl|rfl|rfl
  · exact ⟨v,.inl rfl,(b.between x).2⟩
  · exact ⟨-v,.inr rfl,by rw [show x+p-v = x+(p-v) by abel]; exact (b.reverse.between x).2⟩
  · exact ⟨v,.inl rfl,(b.exchange.between x).2⟩
  · exact ⟨-v,.inr rfl,by rw [show x+q-v = x+(q-v) by abel]; exact (b.exchange.reverse.between x).2⟩

namespace Fold
variable {f : Fold w}

/-- If the chosen pairing edge is not the center of a five-site profile,
the true center is common to the pair and must see an axial neighbor.
The axial neighbor has the wrong color for this. -/
theorem Clear.guard (g : f.Clear x) (o : y ∈ f.opps x)
    (guard : ∀ t ∈ common x y, ∃ u, Adj x u ∧ Adj t u ∧ f.Same x u) :
    f.opps x ⊆ fan x y := by
  intro z hz
  have z' := (f.mem_opps.mp hz).1
  suffices Touch y z by
    rcases this with e|a
    · exact Finset.mem_insert.mpr (Or.inl e)
    · exact Finset.mem_insert_of_mem (mem_common.mpr ⟨z',a⟩)
  obtain ⟨u,m,h|⟨a,b,q,h⟩|h⟩ := g.types o
  · rw [h,Finset.mem_singleton] at hz o
    exact Or.inl (hz.trans o.symm)
  · rw [h] at hz o
    exact q.touch o hz
  · rw [h] at o hz
    rcases fan_at o with e|a
    · exact e.symm ▸ fan_at hz
    · obtain ⟨t,xt,ut,e⟩ := guard u (mem_common.mpr ⟨mark_adj m,adj_symm a⟩)
      have ht : t ∈ f.opps x := by
        rw [h]
        exact Finset.mem_insert_of_mem (mem_common.mpr ⟨xt,ut⟩)
      exact ((f.mem_opps.mp ht).2 e).elim

def Sealed (f : Fold w) (x d : Site) :=
  f.opps x ⊆ fan x (x+d) ∧ f.opps (x+d) ⊆ fan (x+d) x

theorem seal_pair (b : Frame d v p q) (gx : f.Clear x) (gy : f.Clear (x+d))
    (o : f.Opp x (x+d))
    (row : ∀ u, u = v ∨ u = -v → f.Same x (x+u) ∧ f.Same (x+d) (x+u+d)) :
    f.Sealed x d := by
  have op := f.mem_opps.mpr ⟨adj_add b.normal x,o⟩
  have dir : ∀ u, u = v ∨ u = -v → u ∈ dirs := by
    rintro u (rfl|rfl)
    · exact b.axis
    · exact dir_neg b.axis
  constructor
  · apply gx.guard op
    intro t c
    obtain ⟨u,s,h⟩ := b.guard c
    exact ⟨x+u,adj_add (dir u s) _,adj_symm (mem_common.mp h).1,(row _ s).1⟩
  · apply gy.guard (f.opps_symm op)
    intro t c
    rw [common_comm] at c
    obtain ⟨u,s,h⟩ := b.guard c
    exact ⟨x+u+d,(adj_translate d _ _).mpr (adj_add (dir u s) _),
      adj_symm (mem_common.mp h).2,(row _ s).2⟩

theorem Row.interior {n j : ℕ} (r : f.Row y x d v n) (b : Frame d v p q)
    (lo : 0 < j) (hi : j < n)
    (gx : f.Clear (x+j • v)) (gy : f.Clear (x+j • v+d)) :
    f.Sealed (x+j • v) d := by
  obtain ⟨l,m⟩ := r j hi.le
  apply seal_pair b gx gy (fun h => m (l.trans h))
  rintro u (rfl|rfl)
  · obtain ⟨s,t⟩ := r (j+1) hi
    rw [succ_nsmul,← add_assoc] at s t
    exact ⟨l.symm.trans s,m.same_other t⟩
  · obtain ⟨s,t⟩ := r (j-1) (by omega)
    have e : x+j • v+-v = x+(j-1) • v := by
      conv_lhs => rw [show j = j-1+1 by omega,succ_nsmul]
      abel
    rw [e]
    exact ⟨l.symm.trans s,m.same_other t⟩

end Fold
end FccHP
