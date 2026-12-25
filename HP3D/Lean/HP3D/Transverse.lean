module

public import HP3D.SheetRim

/-! The first nonlinear sheet estimate in the common limit. -/
@[expose] public section
namespace HP3D.Profile
open Filter Topology Lower Scan

/-- Value of the matching edge entering this gap. -/
def debt : Observable := fun a i =>
  if Scan.left a i then if gap a i = 0 then -1 else 1 else 0

theorem debt_step (a : Gaps) (i : ℕ) :
    indicator reserved a i =
      indicator positive a i + indicator matched a i + (debt a (i+1) - debt a i) := by
  have h := left_ok a
  cases r : Scan.left a (i+1)
  · cases l : Scan.left a i
    · simp [indicator,reserved,matched,used,r,l,debt]
    obtain ⟨_,_,v⟩ := h.partner (i:=i) (by simp [used,l])
    rcases v with ⟨v,_⟩|⟨v,_⟩
    · norm_num [indicator,reserved,positive,matched,long,used,r,l,debt,v]
    norm_num [indicator,reserved,positive,matched,long,used,r,l,debt,v,
      show gap a i ≠ 0 by omega]
  have l : Scan.left a i = false := by
    cases v : Scan.left a i
    · rfl
    rw [h.separate i v] at r
    contradiction
  rcases h.allowed i r with ⟨u,v⟩|⟨u,v⟩
  · norm_num [indicator,reserved,positive,matched,long,used,r,l,debt,u,
      show gap a (i+1) ≠ 0 by omega]
  norm_num [indicator,reserved,positive,matched,long,used,r,l,debt,u,v,
    show gap a i ≠ 0 by omega]

theorem Limit.reserved_eq (L : Limit) :
    L.rate reserved = L.rate positive + L.rate matched := by
  have h := Avg.cancel L debt 1 (by intro a i; unfold debt; split_ifs <;> norm_num)
  have e := ((Avg.test L positive).add (Avg.test L matched)).add h
  rw [add_zero] at e
  exact (Avg.test L reserved).unique (e.congr (fun a i => (debt_step a i).symm))

namespace Sample
variable (t : Sample)

theorem shifted_score (h : 6 ≤ t.n) (d : t.Shifts) :
    7*t.len + 2*count Profile.positive t.a t.s t.len ≤
      2*value t.n t.block + 18*t.total h d + 72*t.width := by
  have e : (t.sheet h d).len = t.len := t.shape.symm
  have fits : t.s+(t.sheet h d).len ≤ t.a.length := by rw [e]; exact t.fits
  have u := Slide.transverse fits
  dsimp only at u
  rw [e,← (slice_counts (n:=t.len) t.fits).1] at u
  change 7*t.len+2*count Profile.positive t.a t.s t.len ≤
    2*value 6 t.block + 18*t.total h d + 36*(t.width+t.n) at u
  have := monotone t.block h
  have := t.width_ge
  omega

theorem expected (h : 6 ≤ t.n) (u : t.Good missed) (v : t.Good reserved) :
    7*(t.len:ℝ) + 2*count Profile.positive t.a t.s t.len ≤
      2*value t.n t.block + 18*t.len*t.penalty + 360*t.width := by
  let : Nonempty t.Shifts := ⟨t.emptyShifts⟩
  have w : expect (fun _ : t.Shifts =>
      7*(t.len:ℝ) + 2*count Profile.positive t.a t.s t.len) ≤
      expect (fun d => 2*(value t.n t.block:ℝ) + 18*t.total h d + 72*t.width) := by
    apply expect.mono
    intro d
    exact_mod_cast t.shifted_score h d
  rw [expect.const,expect.add,expect.add,expect.const,expect.const,expect.mul] at w
  linarith only [w,total_le h u v]

theorem transverse (h : 6 ≤ t.n) (u : t.Good missed) (v : t.Good reserved) :
    7 + 2*t.overall Profile.positive ≤ 2*t.score + 18*t.penalty + 180*(1/(t.n:ℝ)) := by
  have e : 180*(1/(t.n:ℝ)) = 360*t.width/(t.len:ℝ) := by
    rw [← mul_div_assoc,mul_one,div_eq_div_iff (by exact_mod_cast t.pos.ne' : (t.n:ℝ) ≠ 0)
      t.len_pos.ne',t.shape]; push_cast; ring
  rw [e,score,overall,mean,← mul_div_assoc,← mul_div_assoc]
  have p := (div_le_div_iff_of_pos_right t.len_pos).mpr (t.expected h u v)
  rw [add_div,add_div,add_div,mul_div_cancel_right₀ _ t.len_pos.ne',
    mul_right_comm 18,mul_div_cancel_right₀ _ t.len_pos.ne'] at p
  exact p

end Sample

theorem Limit.transverse (L : Limit) :
    7+2*L.rate positive ≤ 2*L.Q + 18*L.rate missed*(L.rate positive+L.rate matched) := by
  have h := le_of_tendsto_of_tendsto (((L.tends positive).const_mul 2).const_add 7)
    (((L.score_tends.const_mul 2).add (((L.cap_tends missed).mul (L.cap_tends reserved)).const_mul 18)).add
      (L.small_error.const_mul 180)) (by
        filter_upwards [tendsto_atTop.mp L.grows 6,L.small missed,L.small reserved] with t b u v
        exact t.transverse b u v)
  simpa [L.reserved_eq,mul_assoc] using h

end HP3D.Profile
