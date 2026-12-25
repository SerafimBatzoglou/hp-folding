module

public import FccHP.SortTips

/-! Read a signed tip list from the set of middles. The sign
selects which arm of each visit to use. -/
@[expose] public section
namespace FccHP
open Alphabet
variable {w : Word} {q k M o n m : ℕ} {L : Alphabet q k M}
  {i j : Idx w} {a t : Tag q} {xs ys : List (Tag q)} {v : ℕ × ℕ}

variable {e : ℕ} {u : Idx w → Prop} {x y z : Idx w} {a₁ a₂ a₃ : ℕ}

theorem Alphabet.Port.unique (p : L.Port x t m) (p' : L.Port x t n) : m = n := by
  obtain ⟨a,g,rfl⟩ := p
  obtain ⟨b,g',rfl⟩ := p'
  rw [g.unique g']

theorem HasArm.port (h : HasArm L x t) : ∃ m, L.Port x t m := by
  obtain ⟨p,g⟩ := h
  exact ⟨_,p,g,rfl⟩

def PortRow (L : Alphabet q k M) (t : Tag q) (w : Word) (o e : ℕ) (i : Idx w) :=
  o ≤ i.val ∧ i.val < e ∧ Center i ∧ HasArm L i t

theorem PortRow.flip : PortRow L t.flip w o e = PortRow L t w o e := by
  funext i
  apply propext
  have iff : HasArm L i t.flip ↔ HasArm L i t :=
    ⟨fun h => by simpa using h.flip,HasArm.flip⟩
  simp only [PortRow,iff]

theorem Hit.row : Hit L t w o e v ↔
    ∃ x, PortRow L t w o e x ∧ x.val = v.1 ∧ L.Port x t v.2 := by
  constructor
  · rintro ⟨i,eq,l,r,c,p⟩
    obtain ⟨b,g,q⟩ := p
    exact ⟨i,⟨l,r,c,b,g⟩,eq,b,g,q⟩
  · rintro ⟨i,⟨l,r,c,_⟩,eq,p⟩
    exact ⟨i,eq,l,r,c,p⟩

theorem PortRow.eq (p : L.Port x t n) :
    (x.val = v.1 ∧ L.Port x t v.2) ↔ v = (x.val,n) := by
  constructor
  · rintro ⟨eq,g⟩
    exact Prod.ext eq.symm (g.unique p)
  · rintro rfl
    exact ⟨rfl,p⟩

theorem Enclosed.port_one (h : Enclosed w o (L.strand xs))
    (row : ∀ i, PortRow L t w o (o+(L.strand xs).length) i ↔ i = x)
    (p : L.Port x t n) : L.ports t o xs = [(x.val,n)] := by
  apply h.ports_eq (by simp)
  intro v
  simp only [Hit.row,row,exists_eq_left,List.mem_singleton]
  exact PortRow.eq p

theorem Enclosed.port_three (h : Enclosed w o (L.strand xs))
    (row : ∀ i, PortRow L t w o (o+(L.strand xs).length) i ↔ i = x ∨ i = y ∨ i = z)
    (xy : x.val < y.val) (yz : y.val < z.val)
    (p : L.Port x t a₁) (r : L.Port y t a₂) (s : L.Port z t a₃) :
    L.ports t o xs = [(x.val,a₁),(y.val,a₂),(z.val,a₃)] := by
  apply h.ports_eq (by simp [Earlier,xy,yz,xy.trans yz])
  intro v
  simp only [Hit.row,row,List.mem_cons,List.not_mem_nil,or_false,or_and_right,
    exists_or,exists_eq_left,PortRow.eq p,PortRow.eq r,PortRow.eq s]

end FccHP
