module

public import CubicHP.Lateral

/-! Center membership comes from the program address and word parity.
    A white terminal of a strand starting black is a return. -/
@[expose] public section
namespace CubicHP.Spell
open Fold

variable {g m B : ℕ} {ss : List Strand} {f : Fold (word g m ss)}
  {x n : Site} {e : Event g m ss} {i j : Idx (word g m ss)}

/-- A triple level on a strand that starts black. -/
def StartsBlack (g m : ℕ) (ss : List Strand) (b : ℕ) :=
  ∃ pre s post l r, Address g m ss b pre s post l r ∧ s.white = false

def Center (f : Fold (word g m ss)) (x : Site) :=
  White f x ∧ ∃ i j, f.pos i = x ∧ Along i j ∧ Middle j ∧ StartsBlack g m ss j.val

theorem white_pos : White f (f.pos i) ↔ i.val % 2 ≠ CubicHP.black ss := by
  constructor
  · rintro ⟨k,eq,h⟩
    rwa [f.unique eq] at h
  · exact fun h => ⟨i,rfl,h⟩

theorem center_iff (m' : Middle j) (a : Along i j) :
    Center f (f.pos i) ↔ (i.val % 2 ≠ CubicHP.black ss ∧ StartsBlack g m ss j.val) := by
  constructor
  · rintro ⟨w,u,v,eq,b,mv,h⟩
    obtain rfl := f.unique eq
    have t := (syntax_word g m ss).next_terminal m' (along_symm a)
    have e := t.unique_H b a mv.1 m'.1
    exact ⟨white_pos.mp w,e ▸ h⟩
  · rintro ⟨w,p⟩
    exact ⟨white_pos.mpr w,i,j,rfl,a,m',p⟩

theorem Address.starts {b : ℕ} {pre post : List Strand} {s : Strand} {l r : List ℕ}
    (d : Address g m ss b pre s post l r) :
    StartsBlack g m ss b ↔ s.white = false := by
  constructor
  · rintro ⟨_,_,_,_,_,a,u⟩
    rw [(d.unique a).2.1]
    exact u
  · exact fun h => ⟨_,_,_,_,_,d,h⟩

theorem Directed.reverse (d : Directed e i j) : Directed e j i :=
  d.elim (fun h => .inr h.symm) (fun h => .inl h.symm)

theorem Directed.center (d : Directed e i j) :
    Center f (f.pos i) ↔ (i.val % 2 ≠ CubicHP.black ss ∧ e.s.white = false) := by
  rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨k,eq,p⟩ := e.left_level.middle
    have ix : e.left.val = e.base+3 := rfl
    rw [center_iff p (.inr (by omega)),eq,e.left_level.starts]
  · obtain ⟨k,eq,p⟩ := e.right_level.middle
    rw [center_iff p (.inl eq.symm),eq,e.right_level.starts]

theorem Directed.even (d : Directed e i j) (h : e.q = 0 ∨ e.q = 2) :
    i.val % 2 = j.val % 2 := by
  have := e.right_eq
  rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem Directed.same (d : Directed e i j) (h : e.q = 0 ∨ e.q = 2) :
    Center f (f.pos i) ↔ Center f (f.pos j) := by
  rw [d.center,d.reverse.center,d.even h]

theorem across_triple (a : f.Three x n) (c : f.Clean 4 x) :
    Center f x ↔ Center f (back x n) := by
  obtain ⟨i,_,rfl⟩ := a.1.occ
  obtain ⟨_,j,k,bond,step,_,mid,_,ej,ek⟩ := a.triple (syntax_word ..) c
  have e : f.pos k = back (f.pos i) n := by rw [ek,ej]; rfl
  have eq : i.val % 2 = k.val % 2 := by unfold Along at bond step; omega
  rw [← e,center_iff mid bond,center_iff mid (along_symm step),eq]

/-- Recover the exact directed reading giving this physical departure. -/
theorem directed_at (a : f.Three x n) (c : f.Ready 4 x) :
    ∃ e : Event g m ss, ∃ i j, Directed e i j ∧ f.pos i = x := by
  obtain ⟨e,h⟩ := face_event a c
  rcases h with h|h
  · exact ⟨e,_,_,.inl ⟨rfl,rfl⟩,h⟩
  · exact ⟨e,_,_,.inr ⟨rfl,rfl⟩,h⟩

theorem zero_center (a : f.Width x n 0) (c : f.Ready 50 x) (h : Roles B ss) :
    Center f x ↔ Center f (acrossGate x n 0) := by
  obtain ⟨e,i,j,d,rfl⟩ := directed_at a.start c.weaken
  have p := forced (syntax_word ..) d.program.2 a.start c (.inl a)
  have eq : e.q = 0 := by
    rcases e.range h with u|u|u|u
    · exact u
    · have := a.unique (p.2.1 u).1; omega
    · have := a.unique (p.2.2.1 u).1.1; omega
    · have := a.unique (p.2.2.2 u).1; omega
  rw [← (p.1 eq).2.1]
  exact d.same (.inl eq)

end CubicHP.Spell
