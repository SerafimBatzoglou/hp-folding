module

public import SquareFold.DrawingClaims

/-! Simultaneous front and back cross contacts on a height-four link. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

variable {f : ℕ} {d e R : ℤ} {s t : Replay.Ends} {M : ℤ → Prop}

theorem tall_marks (hd : 4 ≤ d) (ed : d%2=0) :
    (tall d 4 (by decide) hd ed).path 1 = (0,1) ∧
    (tall d 4 (by decide) hd ed).path (d-1) = (0,3) := by
  change rise ((d-4)/2) 1 1 = _ ∧ rise ((d-4)/2) 1 (d-1) = _
  constructor
  · rfl
  unfold rise
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  congr 1
  omega

theorem marked_tall (a : Marked s d M) (b : Marked t e (fun i => M (R-i)))
    (room : d+e < R) (hf : flat f) (u : s.short = false) (v : t.short = false) :
    Produces f 3 d e R M (2*(1+s.front*t.front+s.back*t.back)) := by
  have ed := a.ev
  have ee := b.ev
  have hd : 4 ≤ d := by have := a.len; have : d ≠ 2 := (fun q => by simpa [u] using a.short.mpr q); omega
  have he : 4 ≤ e := by have := b.len; have : e ≠ 2 := (fun q => by simpa [v] using b.short.mpr q); omega
  let A := tall d 4 (by decide) hd ed
  let B := tall e 4 (by decide) he ee
  have bf : flat 3 := by unfold flat; decide
  let z := horizontal hf bf (pair A B) False.elim False.elim
    (fun _ => trivial) (fun _ => trivial)
  have x : Bit (s.front*t.front) (z.Earn R M (1,R-1)) := by
    refine a.front.both b.front (fun p q => z.across room (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) p.2 q.2 ?_)
    change Adj (A.path 1) (reflect (B.path 1))
    rw [(tall_marks hd ed).1,(tall_marks he ee).1]
    decide
  have y : Bit (s.back*t.back) (z.Earn R M (d-1,R-(e-1))) := by
    refine a.back.both b.back (fun p q => z.across room (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) p.2 q.2 ?_)
    change Adj (A.path (d-1)) (reflect (B.path (e-1)))
    rw [(tall_marks hd ed).2,(tall_marks he ee).2]
    decide
  have empty : Bit 0 (z.Earn R M (0,0)) := Or.inl rfl
  have result := bonuses z hf bf room (by omega) a.finish b.finish x y empty
    (by simp; omega) (by simp) (by simp; omega)
    (by simp; omega) (by simp; omega) (by simp; omega)
  rwa [add_zero] at result

end SquareFold.Drawing
