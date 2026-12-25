module

public import FccHP.Projection

/-! The pairing direction is consistent on the entire mixed component of
a bend in a box. There is no assumption on the length of the connecting path. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {x y d v p q z t : Site}
  {n i j r : ℕ} {h l : ℕ → Site} {B C : Finset Site}

inductive Reach (f : Fold w) (B : Finset Site) (root : Site) : Site → Prop where
  | start : root ∈ B → f.Reach B root root
  | step {a b} : f.Reach B root a → b ∈ B → b ∈ f.opps a → f.Reach B root b

theorem Reach.mem (a : f.Reach B x y) : y ∈ B := by
  cases a with
  | start e => exact e
  | step _ e _ => exact e

theorem Reach.trans (a : f.Reach B x y) (b : f.Reach B y z) : f.Reach B x z := by
  induction b with
  | start => exact a
  | step _ e o ih => exact ih.step e o

theorem Reach.symm (a : f.Reach B x y) : f.Reach B y x := by
  induction a with
  | start e => exact .start e
  | step h e o ih => exact ((Reach.start e).step h.mem (f.opps_symm o)).trans ih

theorem Reach.mono (a : f.Reach B x y) (sub : B ⊆ C) : f.Reach C x y := by
  induction a with
  | start e => exact .start (sub e)
  | step _ e o ih => exact ih.step (sub e) o

/-- d points from the occupied H side to the non-H side.
The matched point may lie just outside the observation region. -/
def Paired (f : Fold w) (d y : Site) :=
  (y ∈ f.black → y+d ∈ f.opps y) ∧ (y ∉ f.black → y-d ∈ f.opps y)

def orient (f : Fold w) (x d : Site) := if x ∈ f.black then d else -d

theorem orient_dir (f : Fold w) (x : Site) (e : d ∈ dirs) : f.orient x d ∈ dirs := by
  unfold orient
  split
  · exact e
  · exact dir_neg e

theorem paired_edge (e : d ∈ dirs) (a : f.Same x y) (b : f.Opp x (y+d)) :
    f.Paired (f.orient x d) y ∧ f.Paired (f.orient x d) (y+d) := by
  have o : y+d ∈ f.opps y := f.mem_opps.mpr ⟨adj_add e _,fun j => b (a.trans j)⟩
  have l := f.opps_symm o
  unfold Paired orient
  by_cases hx : x ∈ f.black
  · have hy := a.mp hx
    have nz : y+d ∉ f.black := fun hz => b (iff_of_true hx hz)
    simp only [hx,ite_true,add_sub_cancel_right]
    exact ⟨⟨fun _ => o,fun n => (n hy).elim⟩,fun h => (nz h).elim,fun _ => l⟩
  · have ny : y ∉ f.black := fun h => hx (a.mpr h)
    have hz : y+d ∈ f.black := by
      by_contra n
      exact b (iff_of_false hx n)
    simp only [hx,ite_false,sub_neg_eq_add,add_neg_cancel_right]
    exact ⟨⟨fun h => (ny h).elim,fun _ => o⟩,fun _ => l,fun n => (n hz).elim⟩

theorem Half.paired (a : f.Half x z d v p n n h) (e : d ∈ dirs)
    (s : sheet d v n h y) : f.Paired (f.orient x d) y := by
  obtain ⟨i,j,i',j',hit'⟩ := s
  obtain ⟨u,w'⟩ := a.rows i i' j (by omega)
  rcases hit' with rfl|rfl
  · exact (paired_edge e u w').1
  · exact (paired_edge e u w').2

theorem Chart.follows (a : f.Chart x d v p q n h l) (b : Frame d v p q)
    (s : sheet d v n h y) (inside : y ∈ box r x) (margin : 4*r < n)
    (c : f.Clean 3 y) (o : z ∈ f.opps y) : onPatch d v n h l z := by
  obtain ⟨i,j,i',_,s'⟩ := s
  obtain ⟨hi,hj,m⟩ := a.plus.interior b i' s' inside margin
  exact a.neighbor b hi hj m s' c o

theorem Chart.contains (a : f.Chart x d v p q n h l) (b : Frame d v p q)
    (margin : 4*r < n) (c : f.Clean (r+3) x) (reach : f.Reach (box r x) x y) :
    onPatch d v n h l y := by
  induction reach with
  | start =>
    exact .inl ⟨0,n,by omega,by omega,.inl a.center.symm⟩
  | step h _ o ih =>
    rcases ih with l'|r'
    · exact a.follows b l' h.mem margin (c.shift h.mem) o
    · exact Or.symm (a.swap.follows b.exchange r' h.mem margin (c.shift h.mem) o)

theorem Patch.contains (a : f.Patch x d v p q n h l) (b : Frame d v p q)
    (margin : 4*r < n) (c : f.Clean (r+3) x) (reach : f.Reach (box r x) x y) :
    onPatch d v n h l y := a.toChart.contains b margin c reach

/-- A radius 12r+5 suffices around a bend. This result also gives membership
in a particular coordinate patch via Patch.contains. -/
theorem bend_component (e : Adj x y) (o : f.opps x = fan x y)
    (c : f.Clean (12*r+5) x) (reach : f.Reach (box r x) x z) :
    f.Paired (f.orient x (y-x)) z := by
  obtain ⟨v,p,q,b⟩ := Frame.exists_frame e
  obtain ⟨h,l,a⟩ := patch_of_bend (n := 4*r+1) b
    (by rw [show x+(y-x) = y by abel]; exact o) (c.shrink (by omega))
  rcases a.contains b (by omega) (c.shrink (by omega)) reach with u|u
  · exact a.plus.paired e u
  · exact a.minus.paired e u

end FccHP.Fold
