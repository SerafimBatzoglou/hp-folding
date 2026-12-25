module

public import SquareHP.Timed

/-! Convert geometric paths to walks on their assigned tape intervals. -/
@[expose] public section
namespace SquareHP.Draw
variable {x y : Site} {T : Site → Prop} {a b n : ℕ}

theorem Run.timed (r : Run x y (n+1) T) (e : b = a+n) : ∃ f, Timed f a b x y T := by
  obtain ⟨_,f,l,h,s,i,u⟩ := r
  rw [Nat.add_sub_cancel] at h
  have g : Timed f 0 n x y T :=
    ⟨Nat.zero_le _,l,h,fun _ _ t => s _ (by omega),fun _ _ _ t w => i _ _ t (by omega),
      fun _ _ w => u _ (by omega)⟩
  exact ⟨_,g.shift (by omega) (by omega)⟩

theorem Reads.timed {c v} (d : Reads c v 0 n T) (zero : c 0 = 0)
    (l : v 0 = x) (u : v n = y) :
    ∃ f, Timed f 0 (c n) x y T ∧ ∀ k, k ≤ n → f (c k) = v k := by
  obtain ⟨f,g,s,i,w⟩ := d
  have h := g 0 le_rfl (Nat.zero_le _)
  rw [zero] at s i w h
  exact ⟨f,⟨Nat.zero_le _,h.trans l,(g _ (Nat.zero_le _) le_rfl).trans u,s,i,w⟩,
    fun k => g k (Nat.zero_le _)⟩

end SquareHP.Draw

namespace SquareHP.Rails.Size.Program
open Draw
variable {s : Size} (B : s.Program) {t : ℕ}

theorem initial_timed :
    ∃ f, Timed f 0 (B.schedule.firstTime 0) B.firstEnd (B.nextEnd 0) (B.connector 0) := by
  apply B.initial_run.timed
  rw [B.schedule.elapsed (by decide : 0 ≤ 21)]
  simp

theorem connector_timed (h : t < 21) :
    ∃ f, Timed f (B.schedule.lastTime t) (B.schedule.firstTime (t+1))
      (B.armOut t) (B.nextEnd (t+1)) (B.connector (t+1)) :=
  (B.connector_run h).timed (B.schedule.join_time h)

theorem clock_bounds (x : HPos B.schedule.tape.word) :
    B.schedule.firstTime (B.arm x).val ≤ x.val.val ∧
      x.val.val ≤ B.schedule.lastTime (B.arm x).val := B.schedule.bounds x.property

theorem ticks_span (h : t < 21) :
    B.schedule.lastTime t-B.schedule.firstTime t = B.ticks (row t) (s.width (row t)-1) :=
  B.schedule.span_sum h

end SquareHP.Rails.Size.Program
