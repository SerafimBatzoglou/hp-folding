module

public import CubicHP.StackFraction

/-! Convert a unary counter to its canonical binary value by incrementing from zero. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Computability Polynomial

def inc : Tape → Tape
  | [] => [true]
  | false::x => true::x
  | true::x => false::inc x

theorem inc_len (x : Tape) : (inc x).length ≤ x.length+1 := by
  induction x with
  | nil => exact le_rfl
  | cons b t ih => cases b <;> simp [inc]; omega

theorem inc_pos (n : PosNum) : inc (encodePosNum n) = encodePosNum n.succ := by
  induction n with
  | one => rfl
  | bit0 n _ => rfl
  | bit1 n ih => simp [inc,encodePosNum,PosNum.succ,ih]

theorem inc_nat (n : ℕ) : inc (encodeNat n) = encodeNat (n+1) := by
  unfold encodeNat
  rw [Nat.cast_succ,Num.add_one]
  cases (n : Num) with
  | zero => rfl
  | pos p => exact inc_pos p

theorem enc_len (n : ℕ) : (encodeNat n).length ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [← inc_nat]; exact (inc_len _).trans (Nat.add_le_add_right ih _)

def carry : Code :=
  .read .data (fun o => o.getD false)
    (fun o => if o.getD false then .put .work false else .put .data true)

theorem carry_run (x w f : Tape) :
    ∃ t, t ≤ 4*x.length+2*w.length+5 ∧ Run (carry ;;ₛ send .work .data)
      (pack x w f []) (pack (w.reverse ++ inc x) [] f []) t := by
  induction x generalizing w with
  | nil =>
    have h : Run carry (pack [] w f []) (pack [true] w f []) 2 := by
      refine Run.exit none rfl rfl ?_
      rw [pop_data]
      exact put_data _ _ _ _ _
    exact ⟨_,by simp; omega,h.seq (work_data _ _ _ _)⟩
  | cons b x ih =>
    cases b with
    | false =>
      have h : Run carry (pack (false::x) w f []) (pack (true::x) w f []) 2 := by
        refine Run.exit (some false) rfl rfl ?_
        rw [pop_data]
        exact put_data _ _ _ _ _
      exact ⟨_,by simp; omega,h.seq (work_data _ _ _ _)⟩
    | true =>
      obtain ⟨_,le,r⟩ := ih (false::w)
      cases r with
      | @seq _ _ _ _ _ i j a b =>
        have h := Run.repeat (k := Port.data) (s := pack (true::x) w f [])
          (i := 1) (some true) rfl (by rfl) (by rw [pop_data]; exact put_work _ _ _ _ _) a
        simp only [List.length_cons] at le
        simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at b
        exact ⟨_,by rw [List.length_cons]; omega,h.seq b⟩

end CubicHP.Machine.Stack
