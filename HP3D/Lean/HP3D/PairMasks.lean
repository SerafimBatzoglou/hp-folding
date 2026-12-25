module

public import HP3D.PairSum

/-! Rewrite the price at an interior station using one test per
row in each product, including the two consecutive-miss tests. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset Profile
open scoped Classical
noncomputable section

def bothAt (f g : Profile.Test) : Profile.Test := fun a i => f a i && g a i

def doubleD := bothAt missed (after missed)
def doubleM := bothAt reserved (after reserved)
def singleD := bothAt missed oneNext

def cross (s : Slide) (a : Gaps) (r : ℕ) (i : Ix) (f g : Profile.Test) :=
  unitR (s.lookup f a r i.1 i.2) * unitR (s.lookup g a r (target i.1) i.2)

def priceAt (p : Profile.Test → Profile.Test → ℝ) :=
  18*p missed reserved - 4*p singleD reserved - 9*p doubleD doubleM

variable {s : Slide} {a : Gaps} {r k : ℕ} {x : ℤ} {i : Ix}

theorem next_scan (b : s.active k) : odd (target k) = !odd k := by
  have e := (s.target_ok b).2.1
  unfold level targetZ at e
  simp only [level,side] at e
  have := face k
  apply Bool.eq_iff_iff.mpr
  simp only [odd,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

theorem lookup_both (s : Slide) (a : Gaps) (r k : ℕ) (x : ℤ) (f g : Profile.Test) :
    s.lookup (bothAt f g) a r k x = (s.lookup f a r k x && s.lookup g a r k x) := by
  unfold lookup oriented
  split <;> rfl

theorem blocked_band (a : Gaps) (r : ℕ) (b : s.active k) (e : s.band x) :
    s.blocked a r k x = (s.lookup missed a r k x && s.lookup reserved a r (target k) x) := by
  simp [blocked,permit,loanable,b,e]

theorem bit_price (d m f g u : Bool) :
    quote (d && m) (f && g) u =
      18*(unitR d * unitR m) - 4*(unitR (d && u) * unitR m) -
      9*(unitR (d && f) * unitR (m && g)) := by
  cases d <;> cases m <;> cases f <;> cases g <;> cases u <;> norm_num [quote,unitR]

theorem price_eq (h : r+s.len ≤ a.length) (v : s.interior i) :
    s.pay a r i = priceAt (s.cross a r i) := by
  have hk : i.1 ≤ s.last := by unfold interior at v; unfold last; omega
  have b := active_ok v
  have e := inner_ok v
  obtain ⟨l,_,c,_⟩ := s.target_ok b
  have w : later (target i.1) i.2 = later i.1 i.2 := by rw [later,c]; rfl
  have u : s.inner (target i.1) i.2 := by rw [inner,w]; exact e
  have g := after_eq h l u reserved
  rw [w] at g
  rw [pay,ite_eq_left v,blocked_band _ _ b e.1,blocked_band _ _ b e.2,
    after_eq h hk e missed,g,bit_price]
  simp only [priceAt,cross,doubleD,doubleM,singleD,lookup_both]

end
end HP3D.Lower.Slide
