module

public import CubicHP.Face

/-! The two terminals at a clean middle are opposite. The proof only
    uses square closure and the word, without first constructing a slab. -/
@[expose] public section
namespace CubicHP.Fold

variable {w : Word} {i j k : Idx w} {f : Fold w} {x y u v : Site}

theorem opposite_faces (s : Syntax w) (cl : f.Clean 3 x)
    (a : f.Face (x+u) u) (b : f.Face (x+v) v) (ne : v ≠ u) : v = -u := by
  by_contra notopp
  have tr : Across u v := ⟨b.unit,ne,notopp⟩
  have c : f.Clean 2 (x+u) := cl.move a.unit
  have p := a.shift s c tr
  have q := b.shift s (cl.move b.unit) (tr.symm a.unit)
  rw [add_right_comm x v u] at q
  have r : f.Clean 1 (x+u+v) := c.move b.unit
  exact ne (q.unique p s (r.here p.occ))

theorem radial (s : Syntax w) (m : Middle i) (cl : f.Clean 3 (f.pos i))
    (a : Along i j) : f.Face (f.pos j) (f.pos j - f.pos i) := by
  obtain ⟨n,b⟩ := terminal_face f (s.next_terminal m a)
  have e : n = f.pos j - f.pos i :=
    middle_normal s m cl (f.adj_of_along a) (by rw [add_sub_cancel]; exact b)
  exact e ▸ b

theorem middle_straight (s : Syntax w) (m : Middle i) (cl : f.Clean 3 (f.pos i))
    (a : Along i j) (b : Along i k) (ne : k ≠ j) :
    f.pos k - f.pos i = -(f.pos j - f.pos i) := by
  apply opposite_faces (x := f.pos i) s cl
  · rw [add_sub_cancel]
    exact radial s m cl a
  · rw [add_sub_cancel]
    exact radial s m cl b
  · exact fun e => ne (f.unique (sub_left_inj.mp e))

/-- Positions of the two H backbone neighbors and their exposed normals. -/
theorem ends_of_middle (s : Syntax w) (m : Middle i) (cl : f.Clean 3 (f.pos i)) :
    ∃ u ∈ dirs, ∃ j k, Along i j ∧ Along i k ∧ j ≠ k ∧
      f.pos j = f.pos i + u ∧ f.pos k = f.pos i + -u ∧
      f.Face (f.pos j) u ∧ f.Face (f.pos k) (-u) := by
  obtain ⟨j,k,l,r⟩ := s.capped.neighbors m.1
  have a : Along i j := Or.inr l
  have b : Along i k := Or.inl r
  have ne : j ≠ k := by intro eq; subst j; omega
  have e := middle_straight s m cl a b ne.symm
  refine ⟨_,f.adj_of_along a,j,k,a,b,ne,(add_sub_cancel _ _).symm,
    ?_,radial s m cl a,?_⟩
  · rw [← e, add_sub_cancel]
  · rw [← e]
    exact radial s m cl b

/-- A face adjoining a middle must be one of that middle's covalent ends. -/
theorem middle_bond (s : Syntax w) (m : Middle i) (cl : f.Clean 3 (f.pos i))
    (a : f.Face (f.pos j) u) (e : f.pos j = f.pos i+u) :
    Along i j := by
  obtain ⟨v,_,p,q,ip,iq,_,ep,eq,b,_⟩ := ends_of_middle s m cl
  by_cases ve : u = v
  · rw [ve,← ep] at e
    exact (f.unique e).symm ▸ ip
  · rw [e] at a
    rw [ep] at b
    have op := opposite_faces s cl b a ve
    rw [op,← eq] at e
    exact (f.unique e).symm ▸ iq

end CubicHP.Fold
