module

public import SquareHP.FacePath
public import SquareHP.Quadrant

/-! Stop an arbitrary path at the first of two signed coordinate levels.
    The unrestricted path may wander after that hit. -/
@[expose] public section
namespace SquareHP.Quadrant

def Before (s : Signs) (g x : Site) :=
  oriented s.1 (x.1-g.1) < 0 ∧ oriented s.2 (x.2-g.2) < 0

def UpTo (s : Signs) (g x : Site) :=
  oriented s.1 (x.1-g.1) ≤ 0 ∧ oriented s.2 (x.2-g.2) ≤ 0

variable {s : Signs} {g p q : Site} {U : Site → Prop}

theorem Before.step (a : Before s g p) (h : Adj p q) : UpTo s g q := by
  have := unit_cases h
  unfold Before oriented at a
  unfold UpTo oriented
  split_ifs at * <;> omega

theorem UpTo.eq (a : UpTo s g p) (n : ¬Before s g p) : p.1 = g.1 ∨ p.2 = g.2 := by
  unfold Before oriented at n
  unfold UpTo oriented at a
  split_ifs at * <;> omega

theorem stopped (h : Reach U p g) (b : Before s g p) :
    ∃ x, Reach (fun y => U y ∧ UpTo s g y) p x ∧ (x.1 = g.1 ∨ x.2 = g.2) := by
  let V := fun y => U y ∧ UpTo s g y
  have aux (z) (r : Reach U p z) :
      (Reach V p z ∧ Before s g z) ∨
        ∃ x, Reach V p x ∧ (x.1 = g.1 ∨ x.2 = g.2) := by
    induction r with
    | here a => exact .inl ⟨.here ⟨a,b.1.le,b.2.le⟩,b⟩
    | @step x y _ e m ih =>
      rcases ih with ⟨r,l⟩|done
      · have a := l.step e
        have v := r.step e (show V y from ⟨m,a⟩)
        by_cases t : Before s g y
        · exact .inl ⟨v,t⟩
        · exact .inr ⟨y,v,a.eq t⟩
      · exact .inr done
  exact (aux g h).resolve_left (by simp [Before,oriented])

theorem Inside.box {v : Bool} {o z d a b t : ℤ} (u : Inside v o z d a)
    (w : Inside v o z d b) (h : Between a b t) : Inside v o z d t := by
  unfold Between at h
  cases v <;> simp [Inside,oriented] at u w ⊢ <;> omega

theorem Square.path {o : Site} {z d r : ℤ}
    (a : Square s o z d p) (b : Square s o z d q)
    (u : FaceArea o r p) (w : FaceArea o r q)
    (m : ∀ x, Square s o z d x → U x) :
    Reach (fun y => U y ∧ FaceArea o r y) p q := by
  apply Reach.rectangle
  intro x l h
  exact ⟨m x ⟨a.1.box b.1 l,a.2.box b.2 h⟩,u.box w l h⟩

end SquareHP.Quadrant

namespace SquareHP

theorem Reach.relax {U V : Site → Prop} {x y : Site} (p : Reach U x y)
    (h : ∀ z, U z → V z) : Reach V x y := by
  induction p with
  | here a => exact .here (h _ a)
  | step _ e m ih => exact ih.step e (h _ m)

end SquareHP
