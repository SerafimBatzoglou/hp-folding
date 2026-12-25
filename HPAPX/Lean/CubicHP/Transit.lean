module

public import CubicHP.Cross

/-! A terminal determines a unique oriented word gate, even if two
    distinct graph edges were compiled to identical gate lists. -/
@[expose] public section
namespace CubicHP.Spell
open Fold

variable {g m B : ℕ} {ss : List Strand} {f : Fold (word g m ss)}
  {e d : Event g m ss} {i j l : Idx (word g m ss)} {x y z n : Site} {q r : ℕ}

theorem Event.left_inj (h : e.left = d.left) : e = d := by
  have a := e.left_level
  rw [h] at a
  obtain ⟨p,s,t,u,b⟩ := a.unique d.left_level
  obtain ⟨v,w⟩ := List.cons.inj b
  cases e
  cases d
  rw [Event.mk.injEq]
  exact ⟨p,s,t,u,v,w⟩

theorem Event.right_inj (h : e.right = d.right) : e = d := by
  have a := e.right_level
  rw [h] at a
  obtain ⟨p,s,t,u,b⟩ := a.unique d.right_level
  obtain ⟨v,w⟩ := List.append_singleton_inj.mp u
  cases e
  cases d
  rw [Event.mk.injEq]
  exact ⟨p,s,t,v,w,b⟩

theorem Event.left_ne_right (e d : Event g m ss) : e.left ≠ d.right := by
  intro eq
  obtain ⟨i,ei,u⟩ := e.left_level.middle
  obtain ⟨j,ej,v⟩ := d.right_level.middle
  have p : e.left.val = e.base+3 := rfl
  rw [← eq] at ej
  have a : Along e.left i := .inr (by omega)
  have b : Along e.left j := .inl ej.symm
  have tip := (syntax_word ..).next_terminal u (along_symm a)
  obtain rfl := tip.unique_H a b u.1 v.1
  omega

theorem Directed.unique (a : Directed e i j) (b : Directed d i l) : e = d ∧ j = l := by
  rcases a with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases b with ⟨v,rfl⟩|⟨v,rfl⟩
  · obtain rfl := Event.left_inj (u.symm.trans v)
    exact ⟨rfl,rfl⟩
  · exact (e.left_ne_right d (u.symm.trans v)).elim
  · exact (d.left_ne_right e (v.symm.trans u)).elim
  · obtain rfl := Event.right_inj (u.symm.trans v)
    exact ⟨rfl,rfl⟩

def Uses (f : Fold (word g m ss)) (e : Event g m ss) (x y : Site) :=
  ∃ i j, Directed e i j ∧ f.pos i = x ∧ f.pos j = y

def Transit (f : Fold (word g m ss)) (x : Site) (q : ℕ) (y : Site) :=
  ∃ e : Event g m ss, e.q = q ∧ Uses f e x y

theorem Uses.unique (a : Uses f e x y) (b : Uses f d x z) : e = d ∧ y = z := by
  obtain ⟨i,j,p,rfl,rfl⟩ := a
  obtain ⟨u,k,v,h,rfl⟩ := b
  obtain rfl := f.unique h
  obtain ⟨eq,rfl⟩ := p.unique v
  exact ⟨eq,rfl⟩

theorem Transit.unique (a : Transit f x q y) (b : Transit f x r z) : q = r ∧ y = z := by
  obtain ⟨_,rfl,u⟩ := a
  obtain ⟨_,rfl,v⟩ := b
  obtain ⟨rfl,rfl⟩ := u.unique v
  exact ⟨rfl,rfl⟩

theorem Transit.reverse (a : Transit f x q y) : Transit f y q x := by
  obtain ⟨e,rfl,i,j,d,rfl,rfl⟩ := a
  exact ⟨e,rfl,j,i,d.reverse,rfl,rfl⟩

theorem Transit.range (a : Transit f x q y) (h : Roles B ss) :
    q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 4 := by
  obtain ⟨e,rfl,_⟩ := a
  exact e.range h

theorem transit_at (a : f.Three x n) (c : f.Ready 4 x) : ∃ q y, Transit f x q y := by
  obtain ⟨e,i,j,d,rfl⟩ := directed_at a c
  exact ⟨_,_,e,rfl,i,j,d,rfl,rfl⟩

theorem Transit.law (p : Transit f x q y) (a : f.Three x n) (c : f.Ready 50 x)
    (w : f.Width x n 0 ∨ f.Width x n 2) : f.Forced x n y q := by
  obtain ⟨e,rfl,i,j,d,rfl,rfl⟩ := p
  exact forced (syntax_word ..) d.program.2 a c w

theorem Transit.four_black (p : Transit f x 4 y) (h : Roles B ss) : Black f x := by
  obtain ⟨e,u,i,j,d,rfl,rfl⟩ := p
  exact black_pos.mpr (d.black h u)

end CubicHP.Spell
