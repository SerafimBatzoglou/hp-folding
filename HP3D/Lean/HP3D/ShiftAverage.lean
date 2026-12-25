module

public import HP3D.Rolling

/-! Each trial samples two fixed, distinct coordinates of the
offset vector, whatever the locations of the other turns. -/
@[expose] public section
namespace HP3D.Profile.Sample
open Lower Lower.Slide Finset
noncomputable section

variable (t : Sample)
abbrev Shifts := Fin (2*t.n) → Fin t.span

def emptyShifts : t.Shifts := fun _ => ⟨0,t.span_pos⟩

def delta (d : t.Shifts) (k : ℕ) :=
  if h : k < 2*t.n then d ⟨k,h⟩ else ⟨0,t.span_pos⟩

theorem enough_width (h : 6 ≤ t.n) : 2*t.span+6 ≤ t.width := by
  have := Nat.mul_le_mul h (show 1 ≤ t.span from t.span_pos)
  have w := Nat.mul_le_mul_right t.span h
  have u : t.n ≤ t.span := Nat.le_mul_of_pos_right _ t.mpos
  rw [t.width_span]
  omega

def sheet (h : 6 ≤ t.n) (d : t.Shifts) : Slide :=
  ⟨t.n,t.width,t.span,t.pos,t.enough_width h,fun k => (t.delta d k).val,
    fun k => ⟨by omega,by exact_mod_cast (t.delta d k).isLt⟩⟩

def penalty := t.cap missed * t.cap reserved

theorem penalty_nonneg : 0 ≤ t.penalty :=
  mul_nonneg (t.cap_nonneg _) (t.cap_nonneg _)

variable {t} {k x : ℕ} {y : ℤ}

theorem sample_fits (h : 6 ≤ t.n) (hk : k < 2*t.n)
    (b : (t.sheet h t.emptyShifts).band y) :
    base t.width k y + t.span ≤ t.len := by
  have e : base t.width k y + t.span ≤ t.width*(k+1) :=
    ((t.sheet h t.emptyShifts).base_in b k).2
  refine e.trans ((Nat.mul_le_mul_left t.width hk).trans ?_)
  rw [t.shape]
  exact le_of_eq (by ring)

theorem read_eq (h : 6 ≤ t.n) (hk : k < 2*t.n) (d : t.Shifts) (y : ℤ) :
    (t.sheet h d).read t.s k y = t.s + base t.width k y + (d ⟨k,hk⟩).val := by
  simp [Slide.read,sheet,delta,hk]

theorem hit_mean (h : 6 ≤ t.n) (hk : k < 2*t.n)
    (e : (t.sheet h t.emptyShifts).trial k x) :
    let y := previous k x
    expect (fun d : t.Shifts => if (t.sheet h d).hit t.a t.s k x then 1 else 0) =
      mean missed t.a (t.s+base t.width k y) t.span *
      mean reserved t.a (t.s+base t.width (target k) y) t.span := by
  let : Nonempty (Fin t.span) := ⟨⟨0,t.span_pos⟩⟩
  obtain ⟨l,_,_,ne⟩ := (t.sheet h t.emptyShifts).target_ok e.1
  change target k ≤ 2*t.n-1 at l
  have hl : target k < 2*t.n := by have := t.pos; omega
  have v : (⟨target k,hl⟩ : Fin (2*t.n)) ≠ ⟨k,hk⟩ :=
    fun eq => ne (congrArg Fin.val eq)
  dsimp only
  rw [← expect.bit,← expect.bit,← expect.two v]
  congr 1
  funext d
  simp [hit,read_eq h hk,read_eq h hl,indicator,Bool.and_eq_true,ite_and]
  split_ifs <;> rfl

theorem hit_le (h : 6 ≤ t.n) (hk : k < 2*t.n)
    (u : t.Good missed) (v : t.Good reserved)
    (e : (t.sheet h t.emptyShifts).trial k x) :
    expect (fun d : t.Shifts => if (t.sheet h d).charge t.a t.s k x then 1 else 0) ≤
      t.penalty := by
  have b := trial_band e
  have eq (d : t.Shifts) : (t.sheet h d).charge t.a t.s k x =
      (t.sheet h d).hit t.a t.s k x := ite_eq_left (show (t.sheet h d).trial k x from e)
  simp only [eq,hit_mean h hk e]
  have l : target k ≤ 2*t.n-1 := ((t.sheet h t.emptyShifts).target_ok e.1).1
  exact mul_le_mul (t.cap_ge u (sample_fits h hk b))
    (t.cap_ge v (sample_fits h (k:=target k) (by have := t.pos; omega) b))
    (mean_bounds _ _ _ _).1 (t.cap_nonneg _)

end
end HP3D.Profile.Sample
