module

public import CubicHP.Track

/-! A physical interval consists of two one-dimer turns, a common white
    passage, and two black passages. Test it in either direction. -/
@[expose] public section
namespace CubicHP.Fold
variable {w : Word} {f : Fold w} {x n y v u z d t : Site} {l : List ℕ}

def Crossing (f : Fold w) (x n y v : Site) :=
  v = -n ∧ y = acrossGate x n 1 ∧ f.Wall x n 1 ∧ f.Wall y v 1

def SideStep (x n y v : Site) :=
  v = n ∧ ∃ t, Across n t ∧ y = x+t

def Fork (f : Fold w) (x n y v : Site) :=
  f.Crossing x n y v ∨ (SideStep x n y v ∧ f.Clean 19 x ∧ f.Clean 19 y)

theorem SideStep.symm (p : SideStep x n y v) : SideStep y v x n := by
  obtain ⟨rfl,t,a,rfl⟩ := p
  exact ⟨rfl,-t,a.flip,(add_neg_cancel_right ..).symm⟩

theorem Fork.symm (p : f.Fork x n y v) : f.Fork y v x n := by
  rcases p with ⟨rfl,rfl,a,b⟩|h
  · exact .inl ⟨by rw [neg_neg],(across_one_back ..).symm,b,a⟩
  · exact .inr ⟨h.1.symm,h.2.2,h.2.1⟩

/-- Parameterize the first turn from black (x) to white (y). The final
    turn runs from white (u) to black (z). All normals point out. -/
structure Pair (f : Fold w) (x n y v u z d : Site) (l : List ℕ) : Prop where
  plain : Plain l
  first : f.Fork x n y v
  second : f.Fork u (-v) z d
  left : f.View (back x n) (-n) l 2
  mid : f.Track (back y v) (-v) l u
  rev : f.Track (back u (-v)) v l.reverse y
  right : f.View (back z d) (-d) l.reverse 2

theorem Pair.symm (p : f.Pair x n y v u z d l) :
    f.Pair z d u (-v) y x n l.reverse := by
  refine ⟨p.plain.rev,p.second.symm,by rw [neg_neg]; exact p.first.symm,p.right,
    by rw [neg_neg]; exact p.rev,?_,?_⟩
  · rw [neg_neg,List.reverse_reverse]
    exact p.mid
  · rw [List.reverse_reverse]
    exact p.left

theorem Pair.bounce (p : f.Pair x n y v u z d l) (s : Syntax w)
    (h : SideStep x n y v) :
    SideStep u (-v) z d ∧ f.Width u (-v) 2 ∧ f.Width z d 2 := by
  obtain ⟨rfl,t,a,rfl⟩ := h
  obtain ⟨b,q,m⟩ := p.left
  have k := p.mid
  rw [back_slide] at k
  have eq := q.parallel k
  have wu : f.Width u (-v) 2 := by rw [eq]; exact m.shift s a.neg
  rcases p.second with ⟨_,_,w1,_⟩|h
  · have := wu.unique w1.width
    omega
  · refine ⟨h.1,wu,?_⟩
    obtain ⟨⟨rfl,t',a',rfl⟩,cl,_⟩ := h
    have c : f.Wall u (-v) 2 := by
      refine ⟨wu,?_⟩
      exact cl
    exact c.shift s a'

theorem Pair.alert (p : f.Pair x n y v u z d l)
    (a : f.Crossing x n y v) (b : f.Crossing u (-v) z d) :
    f.Warning x n 2 1 ∧ f.Warning y v 1 2 := by
  obtain ⟨rfl,rfl,m,k⟩ := a
  have h := p.mid
  have b1 := b.2.2.1
  rw [neg_neg] at h b1
  have q : f.View (onward x n 1) n l 1 := ⟨u,h,b1⟩
  refine ⟨⟨m.width,l,p.plain,p.left,q⟩,k.width,l,p.plain,?_,?_⟩
  · rw [neg_neg]
    exact q
  · rw [onward,across_one_back,neg_neg]
    exact p.left

/-- Either a width-two reflection, or both signatures of a false turn. -/
def Outcome (f : Fold w) (x n y v : Site) :=
  (SideStep x n y v ∧ f.Width x n 2 ∧ f.Width y v 2) ∨
  (f.Warning x n 2 1 ∧ f.Warning y v 1 2)

theorem Pair.resolve (p : f.Pair x n y v u z d l) (s : Syntax w) :
    f.Outcome x n y v ∧ f.Outcome z d u (-v) := by
  by_cases h : SideStep x n y v
  · obtain ⟨j,a,b⟩ := p.bounce s h
    have back := p.symm.bounce s j.symm
    rw [neg_neg] at back
    exact ⟨.inl ⟨h,back.2.2,back.2.1⟩,.inl ⟨j.symm,b,a⟩⟩
  have h' : ¬ SideStep u (-v) z d := by
    intro a
    have b := (p.symm.bounce s a.symm).1
    rw [neg_neg] at b
    exact h b.symm
  have c := p.first.resolve_right (fun t => h t.1)
  have e := p.second.resolve_right (fun t => h' t.1)
  refine ⟨.inr (p.alert c e),.inr (p.symm.alert ?_ ?_)⟩
  · exact p.second.symm.resolve_right (fun t => h' t.1.symm)
  · rw [neg_neg]
    exact p.first.symm.resolve_right (fun t => h t.1.symm)

end Fold
end CubicHP
