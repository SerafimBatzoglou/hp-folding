module

public import SquareHP.Survival

/-! Inside an admitted gap, two different pitch slots cannot occur in
    the same column interval, even on different rows. -/
@[expose] public section
namespace SquareHP.Rails

theorem slot_mono {a b : ℕ} (base g : ℕ) (le : a ≤ b) : slot base g a ≤ slot base g b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right g le) base

theorem slot_step {a b : ℕ} (base g : ℕ) (lt : a < b) : slot base g a + g ≤ slot base g b := by
  have t := slot_mono base g (show a+1 ≤ b from lt)
  rwa [slot,slot,Nat.succ_mul,← Nat.add_assoc] at t

def AtActivation (j a : ℕ) : Prop := a = 31+33*j ∨ a = 33+33*j

theorem activation_between {a j : ℕ} (p : AtActivation j a) :
    number j 3 ≤ a ∧ a ≤ number (j+1) 0 := by
  unfold AtActivation at p
  unfold number
  omega

theorem Size.activation_inside (s : Size) {l j a : ℕ} (h : Program.Block l)
    (hj : j < s.countF l) (p : AtActivation j a) :
    s.guards/2 ≤ slot s.baseLink (s.pitch l) a ∧
    slot s.baseLink (s.pitch l) a < s.width l - s.guards/2 :=
  ⟨(s.code_inside h hj.le (by decide : 3 ≤ 3)).1.trans
    (slot_mono _ _ (activation_between p).1),
   (slot_mono _ _ (activation_between p).2).trans_lt
    (s.code_inside h (j := j+1) hj (by decide : 0 ≤ 3)).2⟩

namespace Grid.Kept
variable {n k : ℕ} {G : Grid n k} {base g j i m a b : ℕ}
  (K : G.Kept base g j) {r s : Fin 5}
include K

theorem locates (p : AtActivation j a) (x : (G r).Holds i (slot base g a)) :
    G.startGroup base g j ≤ i ∧ i ≤ G.endGroup base g j :=
  ⟨(K.start r).ordered x (slot_mono _ _ (activation_between p).1),
    x.ordered (K.stop r) (slot_mono _ _ (activation_between p).2)⟩

theorem compare (lo : G.startGroup base g j ≤ i) (hi : i ≤ G.endGroup base g j)
    (lo' : G.startGroup base g j ≤ m) (hi' : m ≤ G.endGroup base g j)
    (x : (G r).Holds i (slot base g a)) (y : (G s).Holds m (slot base g b)) (lt : a < b) :
    i < m := by
  have c := K.cheap
  unfold gapRange at c
  apply G.mark_order (b := G.endGroup base g j+1) (K.start r) (K.start s) x y le_rfl lo lo' (Nat.lt_succ_of_le hi)
    (Nat.lt_succ_of_le hi') (g := g) (by omega)
  have := slot_step base g lt
  omega

theorem isolate (p : AtActivation j a) (x : (G r).Holds i (slot base g a))
    (y : (G s).Holds i (slot base g b)) : b = a := by
  obtain ⟨lo,hi⟩ := K.locates p x
  rcases lt_trichotomy b a with lt|e|lt
  · exact False.elim ((Nat.lt_irrefl _) (K.compare lo hi lo hi y x lt))
  · exact e
  · exact False.elim ((Nat.lt_irrefl _) (K.compare lo hi lo hi x y lt))

theorem ordered (x : (G r).Holds i (slot base g (31+33*j)))
    (y : (G s).Holds m (slot base g (33+33*j))) : i < m := by
  obtain ⟨lo,hi⟩ := K.locates (.inl rfl) x
  obtain ⟨u,v⟩ := K.locates (.inr rfl) y
  exact K.compare lo hi u v x y (by omega)

end Grid.Kept
end SquareHP.Rails
