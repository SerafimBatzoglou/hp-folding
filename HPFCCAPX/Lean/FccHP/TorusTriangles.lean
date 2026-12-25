module

public import FccHP.TorusFaces

/-! Gluing creates no triangle. Rotate to a diagonal, project to
the torus, and recover a common label from one private vertex. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}

def Local (M : Scheme n m) (F : Face n m) :=
  (∃ i p, up p ∧ F = upper M i p) ∨ (∃ i p, down p ∧ F = lower M i p)

theorem Link.pair (h : Link M a b) :
    ∃ i, a = tag M i a.1 ∧ b = tag M i b.1 := by
  obtain ⟨i,q,s,_,e⟩ := h
  exact ⟨i,by rw [← show (arc M i q s).1 = a from congrArg Prod.fst e];rfl,
    by rw [← show (arc M i q s).2 = b from congrArg Prod.snd e];rfl⟩

theorem common (l : Link M a b) (r : Link M c a) (priv : ¬shared a.1) :
    ∃ i, a = tag M i a.1 ∧ b = tag M i b.1 ∧ c = tag M i c.1 := by
  obtain ⟨i,h,m⟩ := l.pair
  obtain ⟨j,w,t⟩ := r.pair
  have e : i = j := tag_owner (h.symm.trans t) priv
  subst j
  exact ⟨i,h,m,w⟩

theorem common3 (l : Link M a b) (r : Link M b c) (d : Link M c a)
    (priv : ¬(shared a.1 ∧ shared b.1 ∧ shared c.1)) :
    ∃ i, a = tag M i a.1 ∧ b = tag M i b.1 ∧ c = tag M i c.1 := by
  by_cases u : shared a.1
  · by_cases v : shared b.1
    · obtain ⟨i,z,x,y⟩ := common d r (fun w => priv ⟨u,v,w⟩)
      exact ⟨i,x,y,z⟩
    obtain ⟨i,y,z,x⟩ := common r l v
    exact ⟨i,x,y,z⟩
  exact common l d u

theorem diagonal_local (l : Link M a b) (r : Link M b c) (d : Link M c a)
    (diag : b.1 = north (west a.1)) : Local M (tri a b c) := by
  obtain ⟨p,x,y,z⟩ := split_diagonal diag r.step d.step
  have h : down p := l.alive (s := 0) (by rw [x,y];rfl)
  rcases z with z|z
  · have v : down (west p) := r.alive (s := 1) (by
      rw [y,z]; simp [dart,west,east,north,succ_pred])
    have w : down (south p) := d.alive (s := 2) (by
      rw [z,x]; simp [dart,south,north,succ_pred])
    have m := up_of_three h v w
    obtain ⟨i,f,g,j⟩ := common3 l r d (by rw [x,y]; exact fun e => private_up m ⟨e.1,e.2.1⟩)
    rw [x] at f
    rw [y] at g
    rw [z] at j
    exact .inl ⟨i,p,m,by rw [f,g,j];rfl⟩
  · obtain ⟨i,f,g,j⟩ := common3 l r d (by rw [x,y,z]; exact not_all_shared h)
    rw [x] at f
    rw [y] at g
    rw [z] at j
    exact .inr ⟨i,p,h,by rw [f,g,j];rfl⟩

theorem triangle_iff : Triangle M F ↔ Local M F := by
  constructor
  · rintro ⟨a,b,c,l,r,d,rfl⟩
    rcases one_diagonal l.step r.step d.step with h|h|h
    · exact diagonal_local l r d h
    · rw [rotate]; exact diagonal_local r d l h
    · rw [rotate,rotate b]; exact diagonal_local d l r h
  · rintro (⟨i,p,h,rfl⟩|⟨i,p,h,rfl⟩)
    · exact upper_tri M i h
    · exact lower_tri M i h

end FccHP.Torus
