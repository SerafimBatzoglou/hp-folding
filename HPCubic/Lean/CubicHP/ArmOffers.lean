module

public import CubicHP.ArmTags

/-! Relate the optimizer's actions to contact and witness counts. In
particular the unrestricted strength of a rank-two tip is bounded by
comparing it with a one-reserve double on the very same interval. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
open Arm

structure Input (r : Row) : Prop where
  mono : ∀ {i j}, i ≤ j → j ≤ r.len → r.mass i ≤ r.mass j
  direct : ∀ {i}, i < r.len → r.direct i → r.mass i < r.mass (i+1)

theorem Small.input {p : ℕ → Prop} {i n b : ℕ} (a : Small p i n b)
    (t : ℕ → ℕ) : Input (row p t i n b) := by
  constructor
  · intro j k h l
    rw [a.len] at l
    induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih => exact (ih (by omega)).trans (a.sorted t j l)
  · intro j h l
    rw [a.len] at h
    rw [a.exact_sign t h] at l
    have g := l.2.1
    have low : b ≤ j := by
      by_contra! e
      rw [a.at_zero e.le,a.at_zero (show j+1 ≤ b by omega)] at g
      omega
    have := a.gap t low h
    unfold Row.y at this
    omega

variable {r : Row} {i j s d n q h : ℕ} {k : Kind}

def Kind.tag (h : ℕ) : Kind → Tag
  | .taper => .double h false
  | .spare => .double h true
  | a => .single (a.gross h / 2)

theorem Kind.even (k : Kind) (h : ℕ) : 2*(k.tag h).net = k.gross h := by
  cases k <;> simp [tag,Tag.net,Tag.credit,Tag.fee,gross] <;> omega

theorem Kind.ready (fit : k.fits r j d q h) (pos : 3*q < k.gross h)
    (lim : k = .tip ∨ k = .plain → h ≤ 31) : (k.tag h).Fits d := by
  cases k <;> simp [fits,gross,tag,Tag.Fits] at * <;> omega

theorem Kind.one_reserve (k : Kind) (h : ℕ) (a : k ≠ .spare) :
    (k.tag h).spare = false ∧ k.kept = 2 := by
  cases k <;> simp_all [tag,kept,Tag.spare]

theorem Kind.cost (g : Input r) (a : k.fits r j d q h) (b : h ≤ q)
    (l : j+1+q ≤ r.len) :
    r.mass j + (k.tag h).need ≤ r.mass (j+1+q) := by
  have u := g.mono (show j ≤ j+h by omega) (by omega)
  have v := g.mono (show j ≤ j+q by omega) (by omega)
  have w := g.mono (show j+q ≤ j+1+q by omega) l
  have t : r.mass j + r.y (j+q) ≤ r.mass (j+1+q) := by
    unfold Row.y
    rw [show j+q+1 = j+1+q by omega]
    omega
  cases k with
  | taper | spare =>
    simp only [fits] at a
    have := g.mono (show j ≤ j+(h+2) by omega) (by omega)
    simp only [tag,Tag.need]
    omega
  | octet =>
    simp only [fits] at a
    obtain ⟨rfl,rfl,a⟩ := a
    simp only [timed,Row.y] at a
    have := g.mono (show j ≤ j+1 by omega) (by omega)
    have := g.mono (show j+1 ≤ j+2 by omega) (by omega)
    have := g.mono (show j+2 ≤ j+3 by omega) (by omega)
    simp [tag,Tag.need,Tag.credit,gross]
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    omega
  | five | seven =>
    simp only [fits] at a
    obtain ⟨rfl,a⟩ := a
    simp [tag,Tag.need,Tag.credit,gross]
    omega
  | tip | plain | longSingle | coupled | boost | unit =>
    simp only [fits] at a
    simp [tag,Tag.need,Tag.credit,gross]
    omega

def Maximal (r : Row) (i s n : ℕ) (xs : Plan) :=
  ∀ ys, Allowed r i s n ys → value r i ys ≤ value r i xs

theorem best_max (r : Row) (i s n : ℕ) : Maximal r i s n (optimize r i s n) :=
  fun _ a => (dominates a).weaken

variable {x : Action} {xs : Plan}

theorem Maximal.rest (a : Maximal r i s n (x::xs)) (b : Allowed r i s n (x::xs)) :
    Maximal r (i+x.width) ((s+x.kept)%4) (n-x.width) xs := by
  intro ys g
  have := a (x::ys) ⟨b.1,b.2.1,g⟩
  simp only [value] at this
  omega

theorem Maximal.bound (a : Maximal r i s n (.branch k q h :: xs))
    (b : Allowed r i s n (.branch k q h :: xs)) (g : Input r)
    (l : i+n ≤ r.len) (z : k = .tip ∨ k = .plain) : h ≤ 31 := by
  by_contra! big
  obtain ⟨m,w,t⟩ := b
  have fit := m.2.2.2.2
  have ph : (s+1)%4 = 2 ∧ r.mass (i+1+h)+(h+1) ≤ r.mass (i+1+1+q) := by
    rcases z with rfl|rfl <;> simp only [Kind.fits,Kind.kept,Nat.reduceSub] at fit <;> omega
  have kept : k.kept = 2 := by rcases z with rfl|rfl <;> rfl
  have gain : k.gross h ≤ 4*h := by
    rcases z with rfl|rfl <;> simp only [Kind.gross] <;> omega
  have := m.2.1
  have := m.2.2.2.1
  simp only [Action.width,Action.kept,kept] at w t
  have e := g.mono (show i+1+(h-3+2) ≤ i+1+h by omega) (by omega)
  have ok : Action.Legal r i s (.branch .taper q (h-3)) := by
    refine ⟨by omega,by omega,?_,?_,?_⟩
    · have y := m.2.2.1
      simp only [kept] at y
      exact y
    · simp only [Kind.gross]
      omega
    · simp only [Kind.fits,Kind.kept,Nat.reduceSub]
      omega
  have win := a (.branch .taper q (h-3) :: xs) ⟨ok,w,t⟩
  rcases z with rfl|rfl <;>
    simp only [value,Action.gain,Kind.gross,Action.width,Kind.kept,reduceCtorEq,↓reduceIte] at win <;>
    omega

end CubicHP.Ratio.LocalPlan
