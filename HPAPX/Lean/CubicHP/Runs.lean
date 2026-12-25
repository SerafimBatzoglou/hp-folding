module

public import CubicHP.Syntax

/-! Endpoints and middles are defined by covalent neighbors, not geometry. -/
@[expose] public section
namespace CubicHP
open Letter
variable {w : Word} {i j p : Idx w}

/-- An H with a neighboring P along the backbone. -/
def Terminal (i : Idx w) := i ∈ hs w ∧ ∃ p, Along i p ∧ w.get p = P
/-- An H whose backbone neighbors are both H (used with capped words). -/
def Middle (i : Idx w) := i ∈ hs w ∧ ∀ j, Along i j → j ∈ hs w

theorem terminal_or_middle (h : i ∈ hs w) : Terminal i ∨ Middle i := by
  by_cases m : ∀ j, Along i j → j ∈ hs w
  · exact Or.inr ⟨h,m⟩
  · push Not at m
    obtain ⟨j,a,ne⟩ := m
    refine Or.inl ⟨h,j,a,?_⟩
    rw [mem_hs] at ne
    cases e : w.get j with
    | H => exact False.elim (ne e)
    | P => rfl

theorem Terminal.not_middle (h : Terminal i) : ¬ Middle i := by
  obtain ⟨p,a,e⟩ := h.2
  intro m
  have v := mem_hs.mp (m.2 p a)
  rw [e] at v
  contradiction

theorem Capped.neighbors {w : Word} (h : Capped w) {i : Idx w} (hi : i ∈ hs w) :
    ∃ l r : Idx w, l.val+1 = i.val ∧ i.val+1 = r.val := by
  obtain ⟨l,r⟩ := h i hi
  exact ⟨⟨i.val-1,by omega⟩,⟨i.val+1,r⟩,by dsimp; omega,rfl⟩

theorem Syntax.has_H (s : Syntax w) (hi : i ∈ hs w) :
    ∃ j ∈ hs w, Along i j := by
  obtain ⟨l,r,li,ir⟩ := s.capped.neighbors hi
  have a := (s.win l.val).2.1 (by rw [li, hot_val]; exact hi)
  rw [show l.val+2 = r.val by omega, hot_val, hot_val] at a
  rcases a with h|h
  · exact ⟨l,h,Or.inr li⟩
  · exact ⟨r,h,Or.inl ir⟩

theorem Syntax.unique_P (s : Syntax w) (hi : i ∈ hs w) (ip : Along i p)
    (hp : w.get p = P) (ij : Along i j) (hj : w.get j = P) : p = j := by
  obtain ⟨k,hk,ik⟩ := s.has_H hi
  rw [mem_hs] at hk
  have kp : k.val ≠ p.val := by
    intro e
    obtain rfl := Fin.ext e
    rw [hp] at hk
    contradiction
  have kj : k.val ≠ j.val := by
    intro e
    obtain rfl := Fin.ext e
    rw [hj] at hk
    contradiction
  unfold Along at ip ij ik
  apply Fin.ext
  omega

theorem Syntax.not_next_middle (s : Syntax w) (mi : Middle i) (mj : Middle j)
    (ij : i.val+1 = j.val) : False := by
  obtain ⟨l,_,li,_⟩ := s.capped.neighbors mi.1
  obtain ⟨_,r,_,jr⟩ := s.capped.neighbors mj.1
  have four := (s.win l.val).2.2
  rw [show l.val+3 = r.val by omega, show l.val+2 = j.val by omega, li,
    hot_val, hot_val, hot_val, hot_val] at four
  exact four (mi.2 l (Or.inr li)) mi.1 mj.1 (mj.2 r (Or.inl jr))

theorem Syntax.next_terminal (s : Syntax w) (m : Middle i) (a : Along i j) : Terminal j := by
  rcases terminal_or_middle (m.2 j a) with t|n
  · exact t
  · exfalso
    exact a.elim (s.not_next_middle m n) (s.not_next_middle n m)

end CubicHP
