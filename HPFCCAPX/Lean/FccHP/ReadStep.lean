module

public import FccHP.PacketScale

/-! Follow a join specified by the word, starting from a single known
middle. Even the destination position is a conclusion. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T : ℕ} {L : Alphabet q k M}
  {x y X Y v d p z : Site} {a t u : Tag q} {i j : ℤ} {r s : Idx w}

theorem Section.hit (g : f.Section L v n x X a) (h : f.Section L v n y Y t)
    (hi : Small n i) (hj : Small n j) (site : f.pos r = onRow x v i)
    (join : L.Connects r a s u) (mid : Center s) (hit : f.Through X Y v i j) :
    u = t ∧ f.pos s = onRow y v j := by
  obtain ⟨b,_,atB,center,_⟩ := h _ hj
  have e := (at_indices site atB).mp ((g.transfer h hi hj).mpr hit)
  obtain ⟨same,tag⟩ := join.unique e mid center
  exact ⟨tag,by rw [same]; exact atB⟩

theorem Cut.read_step (c : f.Cut L R T X Y d v p z (-(n : ℤ)) n)
    (g : f.Section L v n x X a) (h : f.Section L v n y Y t)
    (pad : -(n : ℤ) < i ∧ i < n) (site : f.pos r = onRow x v i)
    (join : L.Connects r a s u) (mid : Center s) :
    (u = a ∧ ∃ j, (j = i+1 ∨ j = i-1) ∧ f.pos s = onRow x v j) ∨
    (u = t ∧ ∃ j, Small 1 (j-i) ∧ f.pos s = onRow y v j) := by
  have hi : Small n i := by unfold Small; omega
  rcases c.step hi.1 hi.2 with turn|⟨j,through,bounds⟩
  · left
    rcases turn.index with e|e
    · obtain ⟨tag,pos⟩ := g.hit g hi (j := i+1) (by unfold Small; omega) site join mid e
      exact ⟨tag,i+1,.inl rfl,pos⟩
    · unfold TurnAt at e
      rw [sub_add_cancel] at e
      obtain ⟨tag,pos⟩ := g.hit g hi (j := i-1) (by unfold Small; omega) site join mid (PPBond.symm e)
      exact ⟨tag,i-1,.inr rfl,pos⟩
  · right
    have e := AtGate.displacement c.scale c.frame (c.low _ hi.1 hi.2).1
      (c.high _ hi.1 hi.2).1 (onRow.adj c.edge v i)
    rw [onRow.project c.frame.axis,onRow.project c.frame.axis] at e
    obtain ⟨tag,pos⟩ := g.hit h hi (by unfold Small; omega) site join mid through
    exact ⟨tag,j,by unfold Small; omega,pos⟩

def ReadFrom (f : Fold w) (L : Alphabet q k M) (v : Site) (n : ℕ)
    (x : Site) (a : Tag q) (y : Site) (t : Tag q) :=
  ∀ {i : ℤ} {r s : Idx w} {u : Tag q}, -(n : ℤ) < i ∧ i < n → f.pos r = onRow x v i →
    L.Connects r a s u → Center s →
    (u = a ∧ ∃ j, (j = i+1 ∨ j = i-1) ∧ f.pos s = onRow x v j) ∨
    (u = t ∧ ∃ j, Small 1 (j-i) ∧ f.pos s = onRow y v j)

theorem Transition.read (c : f.Transition L R T v n x y a) :
    f.ReadFrom L v n x a y a.target ∧ f.ReadFrom L v n y a.target x a := by
  obtain ⟨_,_,_,_,_,g,h,cut,_⟩ := c
  exact ⟨fun {_ _ _ _} => cut.read_step g h,fun {_ _ _ _} => cut.rev.read_step h g⟩

theorem Transition.axis (c : f.Transition L R T v n x y a) : v ∈ dirs := by
  obtain ⟨_,_,_,_,_,_,_,cut,_⟩ := c
  exact cut.frame.axis

theorem ReadFrom.cross (g : f.ReadFrom L v n x a y t) (diff : a ≠ t)
    (pad : -(n : ℤ) < i ∧ i < n) (site : f.pos r = onRow x v i)
    (join : L.Connects r a s t) (mid : Center s) :
    ∃ j, Small 1 (j-i) ∧ f.pos s = onRow y v j := by
  rcases g pad site join mid with h|h
  · exact (diff h.1.symm).elim
  · exact h.2

theorem ReadFrom.turn (g : f.ReadFrom L v n x a y t) (diff : a ≠ t)
    (pad : -(n : ℤ) < i ∧ i < n) (site : f.pos r = onRow x v i)
    (join : L.Connects r a s a) (mid : Center s) :
    ∃ j, (j = i+1 ∨ j = i-1) ∧ f.pos s = onRow x v j := by
  rcases g pad site join mid with h|h
  · exact h.2
  · exact (diff h.1).elim

end FccHP.Fold
