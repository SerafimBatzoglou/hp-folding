module

public import FccHP.TurnProbe

/-! Recover the opposite two HHH indices, starting from three
known visits and the word connection of the first. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {x y X Y v d p z : Site} {a b : Tag q} {i j t : ℤ}
  {A B C D E I : Idx w} {P : ℕ → f.Post L R T} {s : ℕ}

theorem Section.identify (g : f.Section L v n x X a) (hi : Small n i)
    (pos : f.pos A = onRow x v i) : Center A ∧ f.TipAt L A a (onRow X v i) := by
  obtain ⟨_,arm,site,mid,_,leg,tip⟩ := g _ hi
  rw [f.unique (pos.trans site.symm)]
  exact ⟨mid,arm,leg,tip⟩

theorem on_row_pair (x v : Site) (i t : ℤ) :
    onRow x v (i+2*t) = onRow x v (i+t) + t • v := by
  rw [show i+2*t = i+t+t by omega,onRow.shift x v (i+t) t]

/-- Seen from the second side of the cut, the first visit is the
anchor. Its opposite partner I is already fixed by the word. -/
theorem Cut.probe (cut : f.Cut L R T X Y d v p z (-(n : ℤ)) n)
    (g : f.Section L v n x X a) (u : f.Section L v n y Y b)
    (sign : t = 1 ∨ t = -1) (hi : Small n i) (hj : Small n j)
    (hi₂ : Small n (i+2*t)) (hj₂ : Small n (j+2*t))
    (lo : f.pos I = onRow x v i) (start : f.pos A = onRow y v j)
    (near : f.pos B = onRow y v (j+t)) (far : f.pos C = onRow y v (j+2*t))
    (link : L.Connects A b I a) (turn : L.Connects B b C b) :
    ∃ D E, f.pos D = onRow x v (i+t) ∧ f.pos E = onRow x v (i+2*t) ∧
      f.TurnProbe L b A B C D E := by
  have hi₁ : Small n (i+t) := by unfold Small at *; omega
  have hj₁ : Small n (j+t) := by unfold Small at *; omega
  have across := (g.transfer u hi hj).mp ((at_indices lo start).mpr link.symm)
  have pair := (u.transfer u hj₁ hj₂).mp ((at_indices near far).mpr turn)
  have opp := cut.anchored sign hi hj hi₂ hj₂ across pair
  obtain ⟨D,E,one,two,edge⟩ := (g.transfer g hi₁ hi₂).mpr opp
  obtain ⟨mi,oi⟩ := g.identify hi lo
  obtain ⟨md,od⟩ := g.identify hi₁ one
  obtain ⟨me,oe⟩ := g.identify hi₂ two
  refine ⟨D,E,one,two,I,a,_,_,_,mi,md,me,link,turn,edge,oi,
    (u.identify hj₁ near).2,(u.identify hj₂ far).2,?_⟩
  rw [on_row_pair Y,add_sub_cancel_left,← onRow.shift]
  exact ⟨od,by rw [← on_row_pair X]; exact oe⟩

end FccHP.Fold
