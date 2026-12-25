module

public import SquareFold.Marked

/-! A single conservative transition is valid on every completion
of the unit information. -/
@[expose] public section
namespace SquareFold.Circle.Partial
open Rung

variable {n m j : ℕ} {c : Fin n → Bool} {g : Fin n → ℕ} {s : Info n}
    {a i k : Fin n} {f : Bool} {r : Mask} {w : Step n}

theorem transition (v : valid m j c g) (t : s.fits g) (free : Free f r)
    (h : passes s c a i k f w = true) :
    Test (dist g a) i k r w.move ∧
    Free (exits s i k f w) (after (dist g a) i k r w.move) ∧
    extra s i k w + s.credit w.x w.y ≤
      Rule.bonus (delta (dist g a) i k w.move) w.move.rule +
        Layer.point (dist g a w.y-dist g a w.x) := by
  rw [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨l,u,b,o,inn⟩,how⟩ := h
  have pos := v.2.2.1
  have left := arc_inc pos l
  have mid := arc_inc pos u
  have right := arc_inc pos b
  have dl := order_turn g a i w.x l
  have dm := order_turn g a w.x w.y u
  have dr := order_turn g a w.y k b
  have total := order_turn g a i k (l.trans (u.trans b))
  have dp : 0 < dist g i w.x := by omega
  have ep : 0 < dist g w.y k := by omega
  have ip : 0 < dist g w.x w.y := by omega
  have par := arc_parity v i w.x
  have odd := (arc_parity v i k).not.mpr o
  have odd' := (arc_parity v w.x w.y).not.mpr inn
  have inpay := credit_le pos t ip
  rw [dm]
  refine ⟨⟨left,mid,right,?_⟩,?_⟩
  · cases mode : w.mode <;>
      simp only [Step.move,mode,delta,Rule.valid,Rule.evenPair,Rule.oddArm,dl,dr] <;>
      simp only [mode,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at how
    · have := par.mpr how
      omega
    · have := par.not.mpr how.1.1
      have := forced_long pos t dp how.1.2
      have := forced_long pos t ep how.2
      omega
    · have := par.not.mpr how.1
      refine ⟨dp,ep,by omega,by omega,?_⟩
      rcases how.2 with clear|unit
      · exact ⟨fun _ => (free clear).1,fun _ => (free clear).2⟩
      have := forced_short t dp unit.1
      have := forced_short t ep unit.2
      exact ⟨fun z => by omega,fun z => by omega⟩
    · have := par.mpr how.1
      exact ⟨by omega,fun _ => (free how.2).1,(free how.2).2⟩
  · cases mode : w.mode <;>
      simp only [after,Step.move,mode,delta,dl,dr,Rule.out,Rule.bonus,exits,extra,
        fresh,mask,Free,Bool.and_eq_true]
    · exact ⟨fun b => ⟨Or.inl (free b).1,Or.inl (free b).2⟩,Nat.add_le_add_left inpay _⟩
    · exact ⟨fun _ => ⟨trivial,trivial⟩,Nat.add_le_add_left inpay _⟩
    · exact ⟨fun b => ⟨forced_short t dp b.1,forced_short t ep b.2⟩,
        Nat.add_le_add (Nat.add_le_add (credit_le pos t dp) (credit_le pos t ep)) inpay⟩
    · exact ⟨fun h => by contradiction,Nat.add_le_add_left inpay _⟩

end SquareFold.Circle.Partial
