module

public import SquareHP.ShortWindow
public import SquareHP.Scale

/-! Window arithmetic in units of the pitch. The incoming guard link
    is slot zero. The outgoing guard link has residue 6 modulo 33. -/
@[expose] public section
namespace SquareHP.Rails

def slot (base g a : ℕ) := base + a*g
def number (j u : ℕ) := 18+33*j+u

/-- An overestimate of the non-numbered exceptions allowed on a row.
    Movements and guard links are allowed on both boundaries. The two
    activation slots have residues 31 and 0 on an outer boundary. -/
def special (outer : Bool) (a : ℕ) : Prop :=
  a%33 = 0 ∨ a%33 = 6 ∨ a%33 = 10 ∨ a%33 = 29 ∨ (outer = true ∧ a%33 = 31)

theorem central_gap {a b : ℕ} (x : special false a) (y : special false b) (lt : a < b) :
    a+4 ≤ b := by
  simp only [special,Bool.false_eq_true,false_and,or_false] at x y
  omega

theorem outer_gap {a b : ℕ} (x : special true a) (y : special true b) (lt : a < b) :
    a+2 ≤ b := by
  unfold special at x y
  omega

theorem number_clear {j u a : ℕ} {outer : Bool} (p : u ≤ 3)
    (x : number j u ≤ a+3) (y : a ≤ number j u+3) : ¬special outer a := by
  unfold number at x y
  unfold special
  omega

/-- A window chooses the four interval ordinals of a cheap inner block. -/
structure Window {n k : ℕ} (G : Grid n k) (base g : ℕ) where
  idx : ℕ → ℕ
  ok : ∀ u, u ≤ 3 → idx u + 1 < k
  strict : ∀ u v, u < v → v ≤ 3 → idx u < idx v
  narrow : ∀ u, u ≤ 3 → 4*G.cost (idx u) < g
  span : ∀ u v, u ≤ 3 → v ≤ 3 → ∀ r x y,
    (G r).Holds (idx u) x → (G r).Holds (idx v) y → 4*y < 4*x+13*g

namespace Grid
variable {n k base g t j : ℕ} (G : Grid n k) (r : Fin 5)

def four (frame : G.Framed r base g t) (h : j ≤ t)
    (cheap : 4*G.charge (G.marks r base g j) < g) : Window G base g where
  idx u := (G r).holder (codePos base g j u)
  ok u p := (frame j h u p).1
  strict _ _ lt b := G.increasing r frame h cheap lt b
  narrow u a := by
    have z : G.cost ((G r).holder (codePos base g j u)) ≤ G.charge (G.marks r base g j) :=
      Finset.single_le_sum (f := G.cost) (fun _ _ => Nat.zero_le _) (G.inside r frame h a)
    omega
  span _ _ a b _ _ _ x y :=
    G.span r frame h cheap (G.inside r frame h a) (G.inside r frame h b) x y

end Grid

namespace Window
variable {n k base g : ℕ} {G : Grid n k} (W : Window G base g)
  {u v a b : ℕ} {r : Fin 5}

def atSlot (r : Fin 5) (u a : ℕ) := (G r).Holds (W.idx u) (slot base g a)

theorem short (p : u ≤ 3) (q : v ≤ 3) (x : W.atSlot r u a) (y : W.atSlot r v b) :
    b ≤ a+3 := by
  have z := W.span u v p q r _ _ x y
  by_contra! bad
  have e := Nat.mul_le_mul_right g (show a+4 ≤ b by omega)
  rw [Nat.add_mul] at e
  unfold slot at z
  omega

theorem unique (p : u ≤ 3) (x : W.atSlot r u a) (y : W.atSlot r u b) : a = b := by
  have z := W.narrow u p
  have w : (G r).skipped (W.idx u) ≤ G.cost (W.idx u) :=
    Finset.single_le_sum (f := fun s => (G s).skipped (W.idx u))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  unfold RankList.skipped at w
  unfold atSlot RankList.Holds slot at x y
  rcases lt_trichotomy a b with l|e|l
  · have h := Nat.mul_le_mul_right g (show a+1 ≤ b from l)
    rw [Nat.succ_mul] at h
    omega
  · exact e
  · have h := Nat.mul_le_mul_right g (show b+1 ≤ a from l)
    rw [Nat.succ_mul] at h
    omega

theorem increasing (lt : u < v) (q : v ≤ 3) (x : W.atSlot r u a) (y : W.atSlot r v b) :
    a < b := by
  by_contra! le
  exact (not_lt_of_ge (RankList.Holds.ordered y x (Nat.add_le_add_left
    (Nat.mul_le_mul_right g le) base))) (W.strict _ _ lt q)

end Window
end SquareHP.Rails
