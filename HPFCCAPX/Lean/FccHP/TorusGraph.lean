module

public import FccHP.TorusArray
public import FccHP.RootNames

/-! The three literal arrays in the graph-family input format.
The final array reverses CA to AC. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}

abbrev Index (n m : ℕ) := Fin (count n m)

def nameArc (e : Arc n m) := Prod.map (vid n m) (vid n m) e

def graph (M : Scheme n m) : Tripartite (Fin (labels n m)) (count n m) where
  ab k := nameArc (row M 0 k)
  bc k := nameArc (row M 1 k)
  ac k := (nameArc (row M 2 k)).swap

theorem name_inj : Function.Injective (nameArc (n := n) (m := m)) :=
  fun _ _ h => Prod.ext ((vid n m).injective (congrArg Prod.fst h))
    ((vid n m).injective (congrArg Prod.snd h))

theorem simple (h : Full M) : (graph M).Simple :=
  ⟨name_inj.comp (row_inj h 0),name_inj.comp (row_inj h 1),
    fun _ _ l => row_inj h 2 (name_inj (congrArg Prod.swap l))⟩

variable {k l r : Index n m}

theorem forms :
    (graph M).Forms k l r ↔
    (row M 2 k).2 = (row M 0 l).1 ∧ (row M 0 l).2 = (row M 1 r).1 ∧
    (row M 2 k).1 = (row M 1 r).2 := by
  simp only [Tripartite.Forms,graph,nameArc,Prod.map,Prod.fst_swap,Prod.snd_swap,
    (vid n m).injective.eq_iff]

def face (M : Scheme n m) (k l r : Index n m) : Face n m :=
  {row M 0 l,row M 1 r,row M 2 k}

theorem forms_tri (h : Full M) (good : (graph M).Forms k l r) :
    Triangle M (face M k l r) := by
  obtain ⟨a,b,c⟩ := forms.mp good
  refine ⟨(row M 0 l).1,(row M 0 l).2,(row M 1 r).2,(row_link h 0 l).1,?_,?_,?_⟩
  · rw [b];exact (row_link h 1 r).1
  · rw [← c,← a];exact (row_link h 2 k).1
  · unfold face tri
    rw [show ((row M 0 l).2,(row M 1 r).2) = row M 1 r by rw [b],
        show ((row M 1 r).2,(row M 0 l).1) = row M 2 k by rw [← c,← a]]

theorem ordered (u : Link M a b) (v : Link M b c) (w : Link M c a)
    (x : color a = 0) : ∃ k l r, (graph M).Forms k l r ∧ face M k l r = tri a b c := by
  have y : color b = 1 := by rw [u.color,x];decide
  have z : color c = 2 := by rw [v.color,y];decide
  obtain ⟨l,L⟩ := u.row_exists
  obtain ⟨r,R⟩ := v.row_exists
  obtain ⟨k,K⟩ := w.row_exists
  rw [x] at L
  rw [y] at R
  rw [z] at K
  exact ⟨k,l,r,by rw [forms,L,R,K];exact ⟨rfl,rfl,rfl⟩,by rw [face,L,R,K];rfl⟩

theorem Triangle.indices (h : Triangle M F) : ∃ k l r, (graph M).Forms k l r ∧ face M k l r = F := by
  obtain ⟨a,b,c,u,v,w,rfl⟩ := h
  rcases (three_colors u.color v.color).2.2.2 0 with e|e|e
  · exact ordered u v w e.symm
  · rw [rotate];exact ordered v w u e.symm
  · rw [rotate,rotate b];exact ordered w u v e.symm

end FccHP.Torus
