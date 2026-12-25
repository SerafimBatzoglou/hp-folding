module

public import SquareFold.DrawingPay

/-! Close an inward completion against a complementary arc on the
other side of its opening interface. Work with actual time indices
on the padded circle. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

structure Opening (f : ℕ) (a : ℤ) extends Trail a where
  start : path 0 = left f
  finish : path a = right f
  outside : ∀ i, 0 < i → i < a → ¬free f (path i)

namespace Opening
variable {f : ℕ} {a R : ℤ} (o : Opening f a) (p : Fill f R)

def circuit (i : ℤ) : Site := if i ≤ R then p.path i else o.path (R+a-i)

theorem enter {i : ℤ} (u : i ≤ R) : o.circuit p i = p.path i := ite_eq_left u

theorem exit {i : ℤ} (l : R ≤ i) : o.circuit p i = o.path (R+a-i) := by
  rcases l.eq_or_lt with rfl|h
  · rw [enter _ _ le_rfl,show R+a-R=a by omega,p.finish,o.finish]
  exact ite_eq_right (by omega)

theorem apart {i j : ℤ} (l : 0 ≤ i) (u : i ≤ R) (v : 0 < j) (w : j < a) :
    p.path i ≠ o.path j := by
  intro e
  rcases l.eq_or_lt with rfl|g
  · rw [p.start,← o.start] at e
    have := o.unique 0 j le_rfl o.len v.le w.le e
    omega
  rcases u.eq_or_lt with rfl|h
  · rw [p.finish,← o.finish] at e
    have := o.unique _ _ o.len le_rfl v.le w.le e
    omega
  exact o.outside _ v w (e ▸ p.inside i g h)

def loop (ha : 0 < a) (hr : 0 < R) : Loop (R+a) where
  path := o.circuit p
  positive := by omega
  end_start := by
    rw [o.exit p (by omega),o.enter p hr.le,sub_self,o.start,p.start]
  unique i j il iu jl ju h := by
    by_cases v : i ≤ R
    · rw [o.enter p v] at h
      by_cases w : j ≤ R
      · rw [o.enter p w] at h
        exact p.unique _ _ il v jl w h
      rw [o.exit p (by omega)] at h
      exact (o.apart p il v (by omega) (by omega) h).elim
    rw [o.exit p (by omega)] at h
    by_cases w : j ≤ R
    · rw [o.enter p w] at h
      exact (o.apart p jl w (by omega) (by omega) h.symm).elim
    rw [o.exit p (by omega)] at h
    have := o.unique _ _ (by omega) (by omega) (by omega) (by omega) h
    omega
  step i l u := by
    by_cases v : i < R
    · rw [o.enter p v.le,o.enter p (by omega)]
      exact p.step _ l v
    rw [o.exit p (by omega),o.exit p (by omega),show R+a-i=R+a-(i+1)+1 by omega]
    exact adj_symm (o.step _ (by omega) (by omega))

/-- Allowed outer times include both input anchors. -/
def atOuter (R i : ℤ) := if i = 0 then o.path 0 else o.path (R+a-i)

theorem visible {i : ℤ} (u : i=0 ∨ R ≤ i) :
    o.circuit p i = o.atOuter R i := by
  unfold atOuter
  split
  · subst i
    rw [o.enter p p.len,p.start,o.start]
  rw [o.exit p (by omega)]

structure Earn (R : ℤ) (M : ℤ → Prop) (z : ℤ × ℤ) : Prop where
  first : z.1 = 0 ∨ R ≤ z.1
  second : R ≤ z.2
  lower : 0 ≤ z.1
  upper : z.2 < R+a
  inner : z.1+1 < z.2
  outer : z.2+1 < z.1+(R+a)
  one : M z.1
  two : M z.2
  near : Adj (o.atOuter R z.1) (o.atOuter R z.2)

def Pays (R : ℤ) (M : ℤ → Prop) (k : ℕ) :=
  ∃ S : Finset (ℤ × ℤ), k ≤ S.card ∧ ∀ z ∈ S, o.Earn R M z

theorem collect {w : Word} {s : ℤ} {k l : ℕ} (t : Finset (Idx w))
    (ha : 0 < a) (hr : 0 < R) (len : (w.length:ℤ) ≤ R+a) (lo : 0 ≤ s) (hi : s < R+a)
    (outer : o.Pays R (Present t (R+a) s) k)
    (inner : p.Pays (Present t (R+a) s) l) :
    k+l ≤ paid ((o.loop p ha hr).restrict w len lo hi) t := by
  obtain ⟨S,cs,es⟩ := outer
  obtain ⟨T,ct,et⟩ := inner
  have dis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro z h g
    have := (es z h).first
    have := (es z h).second
    have := (et z g).upper
    have := (et z g).sep
    have := (et z g).fresh
    omega
  refine le_trans ?_ ((o.loop p ha hr).paid_claims t len lo hi (S ∪ T) ?_)
  · rw [Finset.card_union_of_disjoint dis]
    omega
  intro z hz
  rcases Finset.mem_union.mp hz with h|h
  · have q := es _ h
    refine ⟨q.one,q.two,q.inner,q.outer,?_⟩
    change Adj (o.circuit p _) (o.circuit p _)
    rw [o.visible p q.first,o.visible p (Or.inr q.second)]
    exact q.near
  have q := et _ h
  have := q.lower
  have := q.upper
  have := q.sep
  have := q.fresh
  refine ⟨q.a,q.b,q.sep,by omega,?_⟩
  change Adj (o.circuit p _) (o.circuit p _)
  rw [o.enter p (by omega),o.enter p q.upper]
  exact q.near

end Opening
end SquareFold.Drawing
