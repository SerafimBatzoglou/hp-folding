module

public import SquareFold.DrawingOdd

/-! Up to three optional bonuses in the signed horizontal table.
Every nonzero bit carries a proof of its contact. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

def Bit (i : ℤ) (P : Prop) : Prop := i = 0 ∨ i = 1 ∧ P

variable {a b c : ℤ} {P Q S : Prop}

theorem Bit.map (h : Bit a P) (g : P → Q) : Bit a Q :=
  h.imp_right fun e => ⟨e.1,g e.2⟩

theorem Bit.both (h : Bit a P) (k : Bit b Q) (g : P → Q → S) : Bit (a*b) S := by
  rcases h with rfl|⟨rfl,p⟩
  · exact Or.inl (zero_mul _)
  rw [one_mul]
  exact k.map (g p)

theorem Bit.pack {α : Type} [DecidableEq α] {p : α → Prop} {x : α} (h : Bit a (p x)) :
    ∃ s : Finset α, (s.card:ℤ) = a ∧ ∀ z ∈ s, z = x ∧ p z := by
  rcases h with rfl|⟨rfl,v⟩
  · exact ⟨∅,rfl,by simp⟩
  exact ⟨{x},by simp,by simpa using v⟩

variable {f g : ℕ} {d e R : ℤ} {M : ℤ → Prop} {x y z : ℤ × ℤ}

theorem bonuses (t : Tile f g d e) (hf : flat f) (hg : flat g)
    (room : d+e < R) (hd : 0 < d) (A : M d) (B : M (R-e))
    (u : Bit a (t.Earn R M x)) (v : Bit b (t.Earn R M y)) (w : Bit c (t.Earn R M z))
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (tx : (d,R-e) ≠ x) (ty : (d,R-e) ≠ y) (tz : (d,R-e) ≠ z) :
    Produces f g d e R M (2*(1+a+b+c)) := by
  obtain ⟨X,cx,px⟩ := u.pack
  obtain ⟨Y,cy,py⟩ := v.pack
  obtain ⟨Z,cz,pz⟩ := w.pack
  have dis : Disjoint X Y := Finset.disjoint_left.mpr fun i j k =>
    xy ((px i j).1.symm.trans (py i k).1)
  have dis' : Disjoint (X ∪ Y) Z := by
    rw [Finset.disjoint_left]
    intro i j k
    rcases Finset.mem_union.mp j with q|q
    · exact xz ((px i q).1.symm.trans (pz i k).1)
    exact yz ((py i q).1.symm.trans (pz i k).1)
  refine ⟨(X ∪ Y ∪ Z).card,?_,Route.one t (Or.inl hf) (Or.inl hg) room ?_⟩
  · rw [Finset.card_union_of_disjoint dis',Finset.card_union_of_disjoint dis]
    omega
  apply t.with_rung (Or.inl hd) A B
  · intro i hi
    simp only [Finset.mem_union] at hi
    rcases hi with (j|j)|j
    · exact (px i j).2
    · exact (py i j).2
    exact (pz i j).2
  intro h
  simp only [Finset.mem_union] at h
  rcases h with (j|j)|j
  · exact tx (px _ j).1
  · exact ty (py _ j).1
  exact tz (pz _ j).1

structure Marked (s : Replay.Ends) (d : ℤ) (A : ℤ → Prop) : Prop where
  len : 2 ≤ d
  ev : d%2=0
  short : s.short = true ↔ d=2
  start : A 0
  finish : A d
  front : Bit s.front (4 ≤ d ∧ A 1)
  back : Bit s.back (4 ≤ d ∧ A (d-1))
  mid : Bit s.mid (d=2 ∧ A 1)

end SquareFold.Drawing
