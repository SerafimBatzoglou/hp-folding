module

public import FccHP.EvenTile

/-! Occupied visits on a single tile. Seven odd lanes are always
present, including on a tile with no triangle. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits n p g d : ℕ} {pos : 0 < bits} {u v : ℤ}
  {V : Type} {G : Tripartite V g} {c : Selection g} {F : Family bits p g}
  {L R : Equiv.Perm (Fin g)} {i : Fin g} {a : Fin 3} {b : Fin 7}

def Cell (n : ℕ) (u v : ℤ) (k : Grid.Key) :=
  k.2.1 = u ∧ 0 ≤ k.1 ∧ k.1 < 2*(n:ℤ) ∧ v ≤ k.2.2 ∧ k.2.2 < v+7

theorem odd_line (pos : 0 < bits) (hp : 0 < p) (u v : ℤ) :
    ∃ I, Slice pos u 1 (origin bits p) v (Family.idleList pos p) I ∧
      ∀ k, k ∈ I ↔ k.2.1 = u ∧ 0 ≤ k.1 ∧ k.1 < 2*(origin bits p:ℤ) ∧
        k.1%2 = 1 ∧ k.2.2 = v := by
  obtain ⟨I,h,s⟩ := idle_line pos u v hp
  refine ⟨I,s,?_⟩
  rintro ⟨x,y,z⟩
  rw [h]
  constructor
  · rintro ⟨t,w,_,hi,l,e⟩
    simp [Name,lane] at l e ⊢
    omega
  · intro m
    simp only at m
    exact ⟨(x/2).toNat,v,by omega,by omega,rfl,by simp [Name]; omega⟩

structure Tile (pos : 0 < bits) (F : Family bits p g) (L R : Equiv.Perm (Fin g))
    (i : Fin g) (u v : ℤ) (on : Bool) (T : Slot → Keys) : Prop where
  each : ∀ s, Scheduled pos p (entry F pos (address L R (i,s))) (T s)
  sep : ∀ a b, a ≠ b → Disjoint (T a) (T b)
  used : ∀ s, T s = ∅ → on ≠ true ∧ ∃ a, s = .inl a
  inside : ∀ s k, k ∈ T s → Cell (origin bits p) u v k
  full : on → ∀ k, Cell (origin bits p) u v k → ∃ s, k ∈ T s

theorem make_tile (pos : 0 < bits) (hp : 0 < p) (code : V → Fin p → Bits bits)
    (ok : Aligned G c L R) (i : Fin g) (u v : ℤ) :
    ∃ T, Tile pos (G.family code) L R i u v (c i).isSome T := by
  obtain ⟨T,ev⟩ := make_even pos hp code ok i u v
  choose W sl cells using fun b : Fin 7 => odd_line pos hp u (v+b.val)
  have no (a : Fin 3) (b : Fin 7) : Disjoint (T a) (W b) := by
    apply Finset.disjoint_left.mpr
    intro k e o
    have m := ((ev.cells k).mp ⟨a,e⟩).2
    have := (cells b k).mp o
    unfold Rectangle at m
    omega
  refine ⟨Sum.elim T W,?_,?_,?_,?_,?_⟩
  · rintro (a|b)
    · exact ev.each a
    · change Scheduled pos p (entry (G.family code) pos (idleID i b)) (W b)
      rw [entry_idle]
      exact .inl ⟨_,_,1,by decide,sl b⟩
  · rintro (a|b) (a'|b') ne
    · exact ev.sep _ _ (fun e => ne (congrArg Sum.inl e))
    · exact no a b'
    · exact (no a' b).symm
    · apply Finset.disjoint_left.mpr
      intro k m n
      have := (cells b k).mp m
      have := (cells b' k).mp n
      exact ne (congrArg Sum.inr (show b = b' by omega))
  · rintro (a|b) m
    · exact ⟨fun h => ev.used h a m,a,rfl⟩
    · exact (Slice.used (sl b) m).elim
  · rintro (a|b) k h
    · have m := ((ev.cells k).mp ⟨a,h⟩).2
      unfold Rectangle at m
      unfold Cell
      omega
    · have := (cells b k).mp h
      unfold Cell
      omega
  · intro on k m
    unfold Cell at m
    by_cases e : k.1%2 = 0
    · obtain ⟨a,l⟩ := (ev.cells k).mpr ⟨on,by unfold Rectangle; omega⟩
      exact ⟨.inl a,l⟩
    let b : Fin 7 := ⟨(k.2.2-v).toNat,by omega⟩
    exact ⟨.inr b,(cells b k).mpr (by dsimp [b]; omega)⟩

end FccHP.Stack
