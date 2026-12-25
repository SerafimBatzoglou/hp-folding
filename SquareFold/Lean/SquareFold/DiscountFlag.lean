module

public import SquareFold.DiscountLink

/-! If the previous column took our partner and this column
takes our center against a marked opponent, the center is
plain. A unit step then makes its prior flag true. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

variable {u : Bool} {x y : ℤ} {a b c t : Tab}

theorem routed_y (e : route u a.slot b.slot = .inr x) :
    a.slot.partner = some x ∧ ¬ supplies u a.slot.rank b.slot.rank := by
  unfold route at e
  split at e
  · contradiction
  split at e
  · contradiction
  cases e
  exact ⟨by assumption,by assumption⟩

theorem routed_pos {R : Reading ℤ ℤ} (i : a ∈ R.cells) (e : route u a.slot b.slot = .inr x) :
    0 < a.slot.rank := by
  cases a with
  | plain _ _ => contradiction
  | marked _ _ _ => exact marked_pos i

theorem no_increment (l : Link a c) (r : Link b t)
    (p : route u a.slot b.slot = .inr x) (q : route u c.slot t.slot = .inl y)
    (f : 0 < t.slot.rank) : c.slot.rank = 0 := by
  have v := (routed_y p).2
  have z := r.2.resolve_right (fun g => f.ne' g.1)
  rcases l.2 with h|h
  · by_cases j : c.slot.partner = none
    · cases c <;> simp [Cell.slot] at j ⊢
    have i : supplies u c.slot.rank t.slot.rank := by
      unfold route at q
      split at q
      · contradiction
      split at q
      · assumption
      contradiction
    rw [h,z] at i
    exact (v (by simpa [supplies] using i)).elim
  exact h.1

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {rev : Bool}

theorem discount_flag (m : c ∈ (reading d h rev).cells) (l : Link a c) (r : Link b t)
    (p : route u a.slot b.slot = .inr x) (q : route u c.slot t.slot = .inl (x+1))
    (f : 0 < t.slot.rank) :
    ∃ z, c = .plain (x+1) (some z) ∧ z.run.flag ∧
      win u z.run.singles.length (t.slot.rank-1) = 0 := by
  have e := no_increment l r p q f
  have g := route_center q
  obtain ⟨i,j⟩ := routed_y p
  have v := r.2.resolve_right (fun a => f.ne' a.1)
  cases c with
  | marked z t k => exact (Nat.ne_of_gt (marked_pos m) e).elim
  | plain z s =>
    change z = x+1 at g
    subst z
    cases s with
    | none =>
      obtain h|⟨_,h⟩ := l.2
      · change 0 = _ at h
        omega
      rw [h _ rfl] at i
      contradiction
    | some z =>
      obtain ⟨a1,a2⟩ := l.1 _ _ rfl
      have u1 := Option.some.inj (i.symm.trans a1)
      refine ⟨z,rfl,flag_of_unit m (by rw [u1]),?_⟩
      rw [← a2,v,Nat.add_sub_cancel]
      exact (win_cases _ _ _).resolve_right fun p => j (win_iff.mp p)

end SquareFold.Alignment
