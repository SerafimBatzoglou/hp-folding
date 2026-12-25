module

public import FccHP.AnchoredTurn

/-! A chart-independent test for the opposite turn. Use the
actual through of a known triple and the directed displacement
of the PP pair on the same side. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M : ℕ} {L : Alphabet q k M}
  {X Y : Site} {a t : Tag q} {A B C D E D' E' : Idx w}

def TipAt (f : Fold w) (L : Alphabet q k M) (A : Idx w) (a : Tag q) (X : Site) :=
  ∃ b, L.Leg A b a ∧ f.pos b.start = X

theorem TipAt.unique (h : f.TipAt L A a X) (g : f.TipAt L A a Y) : X = Y := by
  obtain ⟨_,p,rfl⟩ := h
  obtain ⟨_,r,rfl⟩ := g
  rw [p.unique r]

theorem TipAt.identify (h : f.TipAt L A a X) (g : f.TipAt L B t X)
    (ma : Center A) (mb : Center B) : A = B := by
  obtain ⟨b,p,e⟩ := h
  obtain ⟨c,r,u⟩ := g
  have same := f.unique (e.trans u.symm)
  have eq := b.unique b.start_mem (by rw [same]; exact c.start_mem)
  subst c
  exact bonded_unique ma mb p.attached r.attached b.stop

/-- A is the through visit, B is the neighboring turn visit and C
the farther one. The PP vector from B to C is applied twice from
the opposite end of the through. D, E are read in that order. -/
def TurnProbe (f : Fold w) (L : Alphabet q k M) (a : Tag q) (A B C D E : Idx w) :=
  ∃ I t O X Y, Center I ∧ Center D ∧ Center E ∧
    L.Connects A a I t ∧ L.Connects B a C a ∧ L.Connects D t E t ∧
    f.TipAt L I t O ∧ f.TipAt L B a X ∧ f.TipAt L C a Y ∧
    f.TipAt L D t (O+(Y-X)) ∧ f.TipAt L E t (O+(Y-X)+(Y-X))

theorem TurnProbe.unique (h : f.TurnProbe L a A B C D E) (g : f.TurnProbe L a A B C D' E') :
    D = D' ∧ E = E' := by
  obtain ⟨i,t,o,x,y,mi,md,me,link,_,_,origin,p,r,u,z⟩ := h
  obtain ⟨j,b,o',x',y',mj,md',me',link',_,_,origin',p',r',u',z'⟩ := g
  obtain ⟨rfl,rfl⟩ := link.unique link' mi mj
  have ho := origin.unique origin'
  have hx := p.unique p'
  have hy := r.unique r'
  subst o' x' y'
  exact ⟨u.identify u' md md',z.identify z' me me'⟩

end FccHP.Fold
