module

public import FccHP.SingleRow

/-! Word bonds of P tips as a partial matching on physical sites. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {x y z d : Site}

def PPBond (f : Fold w) (x y : Site) :=
  ∃ i j : Idx w, f.pos i = x ∧ f.pos j = y ∧ i ∉ hs w ∧ j ∉ hs w ∧
    Tip i ∧ Tip j ∧ Along i j

theorem PPBond.symm (h : f.PPBond x y) : f.PPBond y x := by
  obtain ⟨i,j,a,b,u,v,g,k',e⟩ := h
  exact ⟨j,i,b,a,v,u,k',g,along_symm e⟩

theorem PPBond.adj (h : f.PPBond x y) : Adj x y := by
  obtain ⟨i,j,rfl,rfl,_,_,_,_,e⟩ := h
  exact f.adj_of_along e

theorem PPBond.unique (h : f.PPBond x y) (g : f.PPBond x z) : y = z := by
  obtain ⟨i,j,rfl,rfl,u,v,t,_,e⟩ := h
  obtain ⟨i',k,eq,rfl,_,v',_,_,e'⟩ := g
  have same := f.unique eq
  subst i'
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [show (alt i).card = 1 from t]; decide)
  obtain ⟨edge,ne⟩ := mem_alt.mp ha
  have black : a ∈ hs w := by
    rw [mem_hs] at u ⊢
    cases s : w.get i <;> cases r : w.get a <;> simp_all
  have jk : j = k := by
    have nj : a ≠ j := fun s => v (s ▸ black)
    have nk : a ≠ k := fun s => v' (s ▸ black)
    unfold Along at e e' edge
    have nj' : a.val ≠ j.val := fun s => nj (Fin.ext s)
    have nk' : a.val ≠ k.val := fun s => nk (Fin.ext s)
    apply Fin.ext
    omega
  rw [jk]

theorem PPBond.of_edge {b c : Piece w k M} (e : Along b.start c.start) :
    f.PPBond (f.pos b.start) (f.pos c.start) :=
  ⟨_,_,rfl,rfl,b.white,c.white,b.run.one,c.run.one,e⟩

def AtGate (f : Fold w) (L : Alphabet q k M) (R T : ℕ) (d x : Site) :=
  ∃ A : f.Post L R T, A.dock.d = d ∧ f.pos A.b.start = x

theorem AtGate.sole (h : f.AtGate L R T d x) (space : 2*M+6 ≤ R/4) : f.Sole d x := by
  obtain ⟨A,rfl,rfl⟩ := h
  exact (A.dock.gate space).sole

theorem finish_near (f : Fold w) (b : Piece w k M) : f.pos b.finish ∈ box M (f.pos b.start) := by
  have via (r : ℕ) (h : r < b.len) : f.prefixPath b.start r ∈ box r (f.pos b.start) := by
    induction r with
    | zero => rw [prefix_start]; exact box_refl _ _
    | succ r ih =>
      exact box_add (ih (by omega)) (adj_box (f.mem_opps.mp ((b.walk f).alternating r h)).1)
  have := b.two
  have bound : b.len ≤ M := b.bound
  exact box_mono (via (b.len-1) (by omega)) (by omega)

end FccHP.Fold
