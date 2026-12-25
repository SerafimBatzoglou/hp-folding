module

public import FccHP.Connections

/-! A section records a physical row of HHH middles with the
selected P tips parameterized by precisely the same indices. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T : ℕ} {L : Alphabet q k M}
  {x y X Y v : Site} {a t : Tag q} {i j : ℤ} {b c : Piece w k M}
  {A B : f.Post L R T}

def Section (f : Fold w) (L : Alphabet q k M) (v : Site) (n : ℕ)
    (x X : Site) (a : Tag q) :=
  ∀ i : ℤ, Small n i → ∃ j : Idx w, ∃ b : Piece w k M,
    f.pos j = onRow x v i ∧ Center j ∧ L.Programmed j ∧
    L.Leg j b a ∧ f.pos b.start = onRow X v i

def Joined (f : Fold w) (L : Alphabet q k M) (v : Site) (x : Site) (a : Tag q)
    (y : Site) (t : Tag q) (i j : ℤ) :=
  ∃ u r : Idx w, f.pos u = onRow x v i ∧ f.pos r = onRow y v j ∧ L.Connects u a r t

theorem Joined.rev (h : f.Joined L v x a y t i j) : f.Joined L v y t x a j i := by
  obtain ⟨u,r,b,c,g⟩ := h
  exact ⟨r,u,c,b,g.symm⟩

theorem at_indices {u r : Idx w} (h : f.pos u = onRow x v i) (g : f.pos r = onRow y v j) :
    f.Joined L v x a y t i j ↔ L.Connects u a r t := by
  refine ⟨?_,fun e => ⟨u,r,h,g,e⟩⟩
  rintro ⟨u',r',h',g',e⟩
  rwa [f.unique (h'.trans h.symm),f.unique (g'.trans g.symm)] at e

theorem Section.transfer (s : f.Section L v n x X a) (u : f.Section L v n y Y t)
    (hi : Small n i) (hj : Small n j) :
    f.Joined L v x a y t i j ↔ f.Through X Y v i j := by
  obtain ⟨_,_,eq,_,_,h,site⟩ := s _ hi
  obtain ⟨_,_,eq',_,_,g,site'⟩ := u _ hj
  rw [at_indices eq eq',Through,← site,← site',f.pp_iff h g]

theorem Section.instruction (s : f.Section L v n x X a) (u : f.Section L v n y Y t)
    (hi : Small n i) (hj : Small n j) (e : f.Joined L v x a y t i j) :
    Tag.Join L.optional a t := by
  obtain ⟨_,_,eq,_,prog,_⟩ := s _ hi
  obtain ⟨_,_,eq',mid,_⟩ := u _ hj
  exact prog.join ((at_indices eq eq').mp e) mid

theorem Section.turn (s : f.Section L v n x X a) (hi : Small n i) (hj : Small n (i+1)) :
    f.Joined L v x a x a i (i+1) ↔ f.TurnAt X v i := s.transfer s hi hj

theorem Section.no_turn (s : f.Section L v n x X a) (free : ¬ L.optional a)
    (hi : Small n i) (hj : Small n (i+1)) : ¬f.TurnAt X v i := by
  intro e
  rcases s.instruction s hi hj ((s.turn hi hj).mpr e) with h|⟨h,_⟩
  · exact Tag.target_ne L.guard.size a (congrArg Tag.label h)
  · exact free h

theorem Post.read_section (A : f.Post L R T) (axis : A.Axis v)
    (ok : f.Local L R T (f.pos A.i) (n+5*M)) (space : n+7*M+6 ≤ R/4) :
    f.Section L v n (f.pos A.i) (f.pos A.b.start) A.tag := by
  intro i small
  obtain ⟨j,sj,reindex⟩ := axis.reindex small
  obtain ⟨_,B,h,site⟩ := A.translation ok space sj
  have tag := (Post.aligned A ok space sj h).1
  have center := B.center (by omega)
  have near : f.pos B.i ∈ box n (f.pos A.i) := by
    rw [h.2]; exact zalong A.dock.patch.slab.frame.axis _ sj
  have prog := (ok _ center (box_mono near (by omega))).program
  exact ⟨B.i,B.b,h.2.trans (reindex _).symm,center,prog,by rw [← tag]; exact B.leg,
    site.trans (reindex _).symm⟩

end FccHP.Fold
