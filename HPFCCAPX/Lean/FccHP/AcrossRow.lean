module

public import FccHP.Candidates

/-! With one candidate in the opposite row fixed, every actual PP
partner is either one axial step away or in that same opposite row.
Use the physical axial coordinate (spacing two). -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {x y z d v p a : Site} {A B : f.Post L R T}

theorem AtGate.displacement (scale : Scale R T M) (frame : Frame d v p a)
    (low : f.AtGate L R T d x) (high : f.AtGate L R T (-d) y) (e : Adj x y) :
    -1 ≤ dot y v - dot x v ∧ dot y v - dot x v ≤ 1 := by
  obtain ⟨A,rfl,rfl⟩ := low
  obtain ⟨B,op,rfl⟩ := high
  obtain ⟨r,s,t,h⟩ := Post.facing scale op e
  have g := (h.lower.frame.grid_proj A.dock.base r s t).2.1
  rw [← h.meet.place,dot_sub] at g
  have l := h.meet.parity
  have u : f.pos A.b.start = A.dock.base + A.dock.d := A.dock.hit
  have j : f.pos B.b.start = B.dock.base + B.dock.d := B.dock.hit
  rw [u,j,op,dot_add,dot_neg,frame.dv,dot_add,frame.dv]
  rcases frame.axes A.dock.patch.slab.frame with eq|eq
  · rw [eq] at g; omega
  · rw [eq,dot_comm _ (-v),dot_neg,dot_comm v,dot_comm _ (-v),dot_neg,dot_comm v] at g
    omega

def Matched (f : Fold w) (L : Alphabet q k M) (R T : ℕ) (d x : Site) :=
  f.AtGate L R T d x ∧
  ∃ z, f.PPBond x z ∧ (f.AtGate L R T d z ∨ f.AtGate L R T (-d) z)

def AxialTurn (f : Fold w) (x v : Site) := f.PPBond x (x+v) ∨ f.PPBond x (x-v)

theorem Matched.options (low : f.Matched L R T d x) (scale : Scale R T M)
    (frame : Frame d v p a) (high : f.AtGate L R T (-d) y) (e : Adj x y) :
    f.AxialTurn x v ∨ ∃ m : ℤ, f.PPBond x (y+m • v) ∧
      -1 ≤ dot y v - dot x v + 2*m ∧ dot y v - dot x v + 2*m ≤ 1 := by
  obtain ⟨h,z,g,l|r⟩ := low
  · left
    have large : 100000000*M ≤ R := scale.large
    have := L.bounds
    have := L.large
    rcases Sole.parallel frame (h.sole (by omega)) (l.sole (by omega)) g.adj with rfl|rfl
    · exact .inl g
    · exact .inr g
  · right
    have dz := AtGate.displacement scale frame h r g.adj
    rcases AtGate.candidates scale frame h high r e g.adj with eq|eq|eq
    · subst z
      exact ⟨0,by rw [zero_zsmul,add_zero]; exact g,by omega⟩
    · rw [eq,dot_add,dot_self frame.axis] at dz
      exact ⟨1,by rw [one_zsmul,← eq]; exact g,by omega⟩
    · rw [eq,dot_sub,dot_self frame.axis] at dz
      exact ⟨-1,by rw [neg_zsmul,one_zsmul,← sub_eq_add_neg,← eq]; exact g,by omega⟩

end FccHP.Fold
