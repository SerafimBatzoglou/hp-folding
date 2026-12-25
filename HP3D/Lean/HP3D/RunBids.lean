module

public import HP3D.RunCurrency

/-! The five types of achievable prices and their positive weighted combinations. The physical obligations remain explicit. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

open Formula

inductive Bid where
  | skew
  | steep
  | strip
  | variableDepth (j : ℕ)
  | six (u v rate reward : ℕ)

def Bid.form : Bid → Formula
  | .skew => (16000000:ℤ) • (
      (543:ℤ) • (field .one - field .gap) + (270:ℤ) • field .group +
      (15:ℤ) • (field .group - field .active) - (208:ℤ) • field .request)
  | .steep => (10240000:ℤ) • ((744:ℤ) • field .one - (138:ℤ) • field .gap -
      (145:ℤ) • field .group)
  | .strip => (10240000:ℤ) • ((720:ℤ) • field .one - (75:ℤ) • field .gap -
      (112:ℤ) • field .group + field .strip)
  | .variableDepth j => (15625:ℤ) • field (.variableDepth j)
  | .six u v rate reward =>
      let q := field .cuts
      let b := field .special
      let n := field .col
      let t := field .active
      let pairs := q - t + field .short
      let marks := (2:ℤ) • b - (2:ℤ) • t + q
      let overlap := (2:ℤ) • b - t
      (2048:ℤ) • ((rate:ℤ) • (field .gap - t) + (reward:ℤ) • field .request) +
      (1024000000:ℤ) • ((27:ℤ) • n + (2:ℤ) • t - (16:ℤ) • q - (22:ℤ) • b +
        (2:ℤ) • pairs + (2:ℤ) • marks + overlap) +
      (16000000:ℤ) • ((((4*u+v)*2:ℕ):ℤ) • q + ((4*v+u:ℕ):ℤ) • marks) -
      (500000:ℤ) • (((2*u*u+u*v+2*v*v:ℕ):ℤ) • n)

def Bid.money (b : Bid) := b.form.read

abbrev Menu := List (ℕ × ℕ × ℕ)

def Bid.allowed (menu : Menu) (lo : ℕ) : Bid → Bool
  | .six _ _ r w => menu.contains (lo,r,w)
  | .variableDepth j => decide (j < 12)
  | _ => true

def Physical (menu : Menu) (L : Limit) : Prop :=
  ∀ lo hi, Covers L lo hi → ∀ b : Bid, b.allowed menu lo = true → Earns L b.money

abbrev Bids := List (Bid × ℕ)
def quoted (l : Bids) := l.map fun b => (b.1.money,b.2)

def totalForm (t : Line) : Bids → Formula
  | [] => (0:ℤ) • field .one
  | (p,w)::l => (w:ℤ) • (p.form-t.form) + totalForm t l

theorem totalForm_spec (t : Line) (l : Bids) (i : Gen) (h : i.Valid) :
    (totalForm t l).read i = mix t.money (quoted l) i := by
  induction l with
  | nil => simp [totalForm,Formula.read,mul_price,quoted,mix]
  | cons b l ih =>
    obtain ⟨p,w⟩ := b
    change (totalForm t ((p,w)::l)).read i = mix t.money ((p.money,w)::quoted l) i
    rw [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,← ih,← t.spec i h]
    simp only [totalForm,Bid.money,Formula.read,add_price,sub_price,mul_price]
    push_cast
    ring

structure Row where
  lo : ℕ
  hi : ℕ
  bids : Bids
  fees : Fees

def Row.residual (r : Row) (t : Line) : Formula :=
  (1000:ℤ) • totalForm t r.bids - r.fees.form r.lo r.hi

def Row.ok (r : Row) (menu : Menu) (t : Line) : Bool :=
  !r.bids.isEmpty &&
    r.bids.all (fun b => b.1.allowed menu r.lo && decide (0 < b.2)) &&
    (r.residual t).ok

theorem Row.valid {r : Row} {menu : Menu} {t : Line} {L : Limit}
    (h : r.ok menu t = true) (p : Physical menu L) (b : Covers L r.lo r.hi) :
    t.claim L.stats ≤ L.Q := by
  simp only [ok,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at h
  apply certify (f:=t.money) (returns L _ _ _ _ _ _) b (quoted r.bids) r.fees
  · simpa [quoted] using h.1.1
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e,d⟩ := h.1.2 _ hx
    exact ⟨p _ _ b _ e,d⟩
  intro i hi
  rw [← Fees.spec _ _ _ i hi,← totalForm_spec t r.bids i hi]
  have u := Formula.result h.2 i
  simp only [residual,sub_price,mul_price,Int.cast_ofNat] at u
  unfold Formula.read
  linarith only [u]

end
end HP3D.Profile.Runs
