module

public import HP3D.PairMasks

/-! Average each of the three products separately. Both signs
occur, so the moving-window errors must be two-sided. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

theorem expect.sub {α : Type} [Fintype α] (f g : α → ℝ) :
    expect (fun i => f i - g i) = expect f - expect g := by
  simp [expect,sum_sub_distrib,sub_div]

theorem product_error {p q x y e : ℝ}
    (a : 0 ≤ p ∧ p ≤ 1) (b : 0 ≤ y ∧ y ≤ 1)
    (c : |p-x| ≤ e) (d : |q-y| ≤ e) : |p*q-x*y| ≤ e+e := by
  have h : |p*(q-y)| ≤ e := by
    rw [abs_mul,abs_of_nonneg a.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) a.2).trans d
  have g : |(p-x)*y| ≤ e := by
    rw [abs_mul,abs_of_nonneg b.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) b.2).trans c
  rw [show p*q-x*y=p*(q-y)+(p-x)*y by ring]
  exact (abs_add_le ..).trans (add_le_add h g)

def duo (r : Test → ℝ) (b : Bool) (f g : Test) :=
  r (oriented b f) * r (oriented (!b) g)

def pairPrice (r : Test → ℝ) (b : Bool) := priceAt (duo r b)

namespace Sample

def GoodPairs (t : Sample) := ∀ b,
  t.Good (oriented b missed) ∧ t.Good (oriented b reserved) ∧
  t.Good (oriented b singleD) ∧ t.Good (oriented b doubleD) ∧ t.Good (oriented b doubleM)

variable {t : Sample} {i : Ix} {f g : Test}

theorem window_product (h : 6 ≤ t.n) (l : i.1 < 2*t.n)
    (v : (t.sheet h t.emptyShifts).interior i) (f g : Test) :
    expect (fun d => (t.sheet h d).cross t.a t.s i f g) =
      mean (oriented (odd i.1) f) t.a (t.s+base t.width i.1 i.2) t.span *
      mean (oriented (!odd i.1) g) t.a (t.s+base t.width (target i.1) i.2) t.span := by
  let : Nonempty (Fin t.span) := ⟨⟨0,t.span_pos⟩⟩
  obtain ⟨u,_,_,ne⟩ := (t.sheet h t.emptyShifts).target_ok (active_ok v)
  change target i.1 ≤ 2*t.n-1 at u
  have hl : target i.1 < 2*t.n := by have := t.pos; omega
  have z : (⟨target i.1,hl⟩ : Fin (2*t.n)) ≠ ⟨i.1,l⟩ :=
    fun eq => ne (congrArg Fin.val eq)
  rw [← expect.bit,← expect.bit,← expect.two z]
  congr 1
  funext d
  simp only [cross,lookup,read_eq h l,read_eq h hl,next_scan (active_ok v)]
  rfl

theorem approx_product (h : 6 ≤ t.n) (l : i.1 < 2*t.n)
    (v : (t.sheet h t.emptyShifts).interior i)
    (u : t.Good (oriented (odd i.1) f)) (w : t.Good (oriented (!odd i.1) g)) :
    |expect (fun d => (t.sheet h d).cross t.a t.s i f g) -
      duo t.overall (odd i.1) f g| ≤ 4*(1/(t.n:ℝ)) := by
  have b := (inner_ok v).1
  have k : target i.1 ≤ 2*t.n-1 := ((t.sheet h t.emptyShifts).target_ok (active_ok v)).1
  have hl : target i.1 < 2*t.n := by have := t.pos; omega
  rw [window_product h l v]
  have e := product_error (mean_bounds _ _ _ _) (mean_bounds _ _ _ _)
    (t.rolling u _ (sample_fits h l b)) (t.rolling w _ (sample_fits h hl b))
  unfold duo overall
  exact le_trans e (by linarith)

theorem inner_pay (h : 6 ≤ t.n) (l : i.1 < 2*t.n)
    (v : (t.sheet h t.emptyShifts).interior i) (p : t.GoodPairs) :
    expect (fun d => (t.sheet h d).pay t.a t.s i) ≤
      pairPrice t.overall (odd i.1) + 124*(1/(t.n:ℝ)) := by
  have eq (d : t.Shifts) : (t.sheet h d).pay t.a t.s i =
      priceAt ((t.sheet h d).cross t.a t.s i) := by
    apply price_eq _ (show (t.sheet h d).interior i from v)
    change t.s+2*t.width*t.n ≤ t.a.length
    rw [← t.shape]; exact t.fits
  obtain ⟨m,_,a,b,_⟩ := p (odd i.1)
  obtain ⟨_,r,_,_,c⟩ := p (!odd i.1)
  simp only [eq,pairPrice,priceAt,expect.sub,expect.mul]
  linarith only [(abs_le.mp (approx_product h l v m r)).2,
    (abs_le.mp (approx_product h l v a r)).1,(abs_le.mp (approx_product h l v b c)).1]

theorem pair_bounds (t : Sample) (b : Bool) : -13 ≤ pairPrice t.overall b ∧
    pairPrice t.overall b ≤ 18 := by
  have e (f g : Test) : 0 ≤ duo t.overall b f g ∧ duo t.overall b f g ≤ 1 := by
    unfold duo overall
    exact ⟨mul_nonneg (mean_bounds ..).1 (mean_bounds ..).1,
      (mul_le_of_le_one_left (mean_bounds ..).1 (mean_bounds ..).2).trans (mean_bounds ..).2⟩
  unfold pairPrice priceAt
  constructor <;> linarith only [e missed reserved,e singleD reserved,e doubleD doubleM]

end Sample
end
end HP3D.Profile
