module

public import CubicHP.StackArithmetic
public import CubicHP.Select

/-! Polynomial transducers on families of inputs. A uniform constant key means
one program and one time polynomial, independent of the family member.
Predicates are specified extensionally, by the exact bit written. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack NPComplete.CookLevin

variable {U V : Type} {x y z : U → Bits} {w : V → Bits}
  {n m : U → ℕ} {p q : U → Prop}

abbrev Writes (x y : U → Bits) := Fast (fun _ => ()) x y
abbrev Num (x : U → Bits) (n : U → ℕ) := Count (fun _ => ()) x n

def Test (x : U → Bits) (p : U → Prop) :=
  ∃ b : U → Bool, Writes x (fun u => [b u]) ∧ ∀ u, b u = true ↔ p u

theorem Writes.input (x : U → Bits) : Writes x x := Fast.refl _ _
theorem Writes.fixed (x : U → Bits) (b : Bits) : Writes x (fun _ => b) := Fast.const _ _ _
theorem Num.lit (x : U → Bits) (c : ℕ) : Num x (fun _ => c) := Count.const _ _ _

theorem Writes.via (h : Writes x y) (f : V → U) (s : Writes w (fun v => x (f v))) :
    Writes w (fun v => y (f v)) := s.trans (h.pull f)

theorem Num.via (h : Num x n) (f : V → U) (s : Writes w (fun v => x (f v))) :
    Num w (fun v => n (f v)) := s.trans (h.pull f)

theorem Test.via (h : Test x p) (f : V → U) (s : Writes w (fun v => x (f v))) :
    Test w (fun v => p (f v)) := by
  obtain ⟨b,h,e⟩ := h
  exact ⟨_,h.via f s,fun v => e (f v)⟩

theorem Test.const (x : U → Bits) (a : Prop) : Test x (fun _ => a) := by
  classical
  exact ⟨fun _ => decide a,Writes.fixed _ _,fun _ => decide_eq_true_iff⟩

theorem Test.iff (h : Test x p) (e : ∀ u, p u ↔ q u) : Test x q := by
  obtain ⟨b,h,t⟩ := h
  exact ⟨b,h,fun u => (t u).trans (e u)⟩

theorem Test.neg (h : Test x p) : Test x (fun u => ¬p u) := by
  obtain ⟨b,h,t⟩ := h
  exact ⟨fun u => !(b u),h.map (!·),fun u => by simp [← t u]⟩

theorem Test.and (h : Test x p) (g : Test x q) : Test x (fun u => p u ∧ q u) := by
  obtain ⟨b,h,t⟩ := h
  obtain ⟨c,g,r⟩ := g
  refine ⟨fun u => b u && c u,(h.guard g (Writes.fixed _ [false])).congr ?_,?_⟩
  · intro u
    dsimp only
    cases b u <;> rfl
  intro u
  simp [t u,r u]

theorem Test.or (h : Test x p) (g : Test x q) : Test x (fun u => p u ∨ q u) :=
  (h.neg.and g.neg).neg.iff fun _ => by tauto

theorem Test.imp (h : Test x p) (g : Test x q) : Test x (fun u => p u → q u) :=
  (h.neg.or g).iff fun _ => by tauto

theorem Test.dec (h : Test x p) [∀ u, Decidable (p u)] :
    Writes x (fun u => [decide (p u)]) := by
  obtain ⟨b,h,t⟩ := h
  exact h.congr fun u => by simp [← t u]

theorem Test.branch (h : Test x p) [∀ u, Decidable (p u)]
    (a : Writes x y) (b : Writes x z) :
    Writes x (fun u => if p u then y u else z u) :=
  (h.dec.guard a b).congr fun _ => by simp

theorem Test.cond (h : Test x p) [∀ u, Decidable (p u)] (a : Num x n) (b : Num x m) :
    Num x (fun u => if p u then n u else m u) := by
  apply Fast.congr (h.branch a b)
  intro u
  dsimp only
  split <;> rfl

theorem Num.cmp (h : Num x n) (g : Num x m) : Test x (fun u => n u ≤ m u) :=
  ⟨_,h.le g,fun _ => decide_eq_true_iff⟩

theorem Num.lt (h : Num x n) (g : Num x m) : Test x (fun u => n u < m u) :=
  Num.cmp h.succ g

theorem Num.eq (h : Num x n) (g : Num x m) : Test x (fun u => n u = m u) :=
  ((h.cmp g).and (g.cmp h)).iff fun _ => le_antisymm_iff.symm

theorem Num.pow (h : Num x n) (b : ℕ) : Num x (fun u => n u ^ b) := by
  induction b with
  | zero => exact (Num.lit x 1).congr fun u => (pow_zero (n u)).symm
  | succ b ih => exact (ih.mul h).congr fun u => (pow_succ (n u) b).symm

theorem Num.winner (h : Num x n) {f : U → ℕ → ℕ}
    (compute : ∀ {V : Type} (g : V → U) {w : V → Bits} {j : V → ℕ},
      Writes w (fun v => x (g v)) → Num w j → Num w (fun v => f (g v) (j v))) :
    Num x (fun u => Search.winner (f u) (n u)) := by
  let a := fun u i => unary (Search.winner (f u) i)
  apply Fast.fold (a := a) h (Fast.const _ _ [])
    (h.bound.range fun u i l => (Search.winner_le (f u) i).trans l)
  let s := Advance.source (fun _ => ()) x n a
  let j := Advance.index (fun _ => ()) x n a
  have prev : Num _ (fun v : Visit n => Search.winner (f v.1) v.2.val) :=
    Advance.state (fun _ => ()) x n a
  have test := (compute Sigma.fst s prev).cmp (compute Sigma.fst s j)
  apply Count.congr (test.cond j prev)
  intro v
  exact (Search.winner.eq_2 _ _).symm

end CubicHP.Ratio.Cost
