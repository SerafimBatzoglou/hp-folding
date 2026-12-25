module

public import SquareHP.TapeSupport

/-! Induct on the number of finished arms, preserving all literal
    H positions. At 21 the endpoint is the final site of the word. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open Draw
variable {s : Size} (B : s.Program) (v : Positions) (T : Regions)

structure Written (t : ℕ) (f : ℕ → Site) : Prop where
  path : Timed f 0 (B.schedule.firstTime t) B.firstEnd (B.nextEnd t) (B.reached T t)
  marks : ∀ x : HPos B.schedule.tape.word, (B.arm x).val < t →
    x.val.val ≤ B.schedule.firstTime t ∧ f x.val.val = v (B.lineNo x) (B.loc x)

theorem write_zero : ∃ f, B.Written v T 0 f := by
  obtain ⟨f,h⟩ := B.initial_timed
  refine ⟨f,⟨h.order,h.first,h.last,h.step,h.unique,?_⟩,fun _ a => by omega⟩
  exact fun j l u => .inr ⟨0,le_rfl,h.inside j l u⟩

namespace Rows
variable {B v T} (r : B.Rows v T) {t : ℕ} {f : ℕ → Site}
include r

theorem write_next (ht : t < 21) (u : B.Written v T t f) :
    ∃ F, B.Written v T (t+1) F := by
  obtain ⟨g,a,w⟩ := r.arm_timed ht
  obtain ⟨k,b⟩ := B.connector_timed ht
  have q := u.path
  rw [nextEnd,ite_eq_right ht.ne] at q
  obtain ⟨G,d,l,z⟩ := q.combine a (r.entry_meeting ht)
    (U := B.leaving T t) (fun _ => Or.inl) (fun _ => Or.inr)
  obtain ⟨F,h,c,_⟩ := d.combine b (r.exit_meeting ht) (B.reached_more T)
    (fun _ y => .inr ⟨t+1,le_rfl,y⟩)
  refine ⟨F,h,?_⟩
  intro x e
  rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e)) with i|i
  · obtain ⟨m,n⟩ := u.marks x i
    have t' := m.trans a.order
    exact ⟨t'.trans b.order,(c _ (Nat.zero_le _) t').trans ((l _ (Nat.zero_le _) m).trans n)⟩
  have d := B.clock_bounds x
  rw [i] at d
  exact ⟨d.2.trans b.order,(c _ (Nat.zero_le _) d.2).trans ((z _ d.1 d.2).trans (w x i))⟩

theorem write_all (h : t ≤ 21) : ∃ f, B.Written v T t f := by
  induction t with
  | zero => exact B.write_zero v T
  | succ t ih =>
    obtain ⟨f,w⟩ := ih (by omega)
    exact r.write_next h w

end Rows
end SquareHP.Rails.Size.Program
