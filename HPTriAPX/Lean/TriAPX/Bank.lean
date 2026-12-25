module
public import TriAPX.Periodic

/-! Restrict the actual marker scan to a list with periodic labels.
The ranks count positions in this list, allowing arbitrary intervening
word material and omissions. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {s p : ℕ} {f : Fold w}

structure Bank (w : Word) (p : ℕ) where
  sites : Finset (Idx w)
  marked : sites ⊆ markers w
  rank : Idx w → ℕ
  bounded : ∀ i ∈ sites, rank i < sites.card
  sorted : ∀ i ∈ sites, ∀ j ∈ sites, i.val < j.val ↔ rank i < rank j
  period : ∀ i ∈ sites, ∀ j ∈ sites, i.val < j.val →
    (block w i).card = (block w j).card → ∃ k : ℕ, rank j = rank i + k*p

namespace Bank
variable (B : Bank w p) {i j : Idx w} {a b : Edge w} {u : Bool}

def inner (f : Fold w) := f.scan.filter fun a => roots a ⊆ B.sites
def layer (f : Fold w) (u : Bool) := (B.inner f).filter fun a => f.page a = u

def L (a : Edge w) := B.rank (root w a.1)
def R (a : Edge w) := B.rank (root w a.2)

theorem unique (hi : i ∈ B.sites) (hj : j ∈ B.sites) (eq : B.rank i = B.rank j) : i = j := by
  have := B.sorted i hi j hj
  have := B.sorted j hj i hi
  exact Fin.ext (by omega)

theorem info (ha : a ∈ B.layer f u) :
    a ∈ f.scan ∧ root w a.1 ∈ B.sites ∧ root w a.2 ∈ B.sites ∧ f.page a = u := by
  obtain ⟨m,n⟩ := mem_filter.mp ha
  obtain ⟨t,k⟩ := mem_filter.mp m
  exact ⟨t,k (by simp [roots]),k (by simp [roots]),n⟩

theorem nested (cap : Isolated w) (tail : Tailed w s) (f : Fold w) (u : Bool) :
    Nested (B.layer f u) B.L B.R p where
  ordered a ha := by
    obtain ⟨m,x,y,_⟩ := B.info ha
    exact (B.sorted _ x _ y).mp (f.scan_order cap m)
  multiple a ha := by
    obtain ⟨m,x,y,_⟩ := B.info ha
    exact B.period _ x _ y (f.scan_order cap m) (f.scanned m).2.2.2
  compare a ha b hb ne le := by
    obtain ⟨m,x,y,g⟩ := B.info ha
    obtain ⟨n,z,t,h⟩ := B.info hb
    have d := disjoint_left.mp (f.scan_unique m n (Ne.symm ne))
    have distinct {i j} (ix : i ∈ B.sites) (jy : j ∈ B.sites)
        (ia : i ∈ roots a) (jb : j ∈ roots b) : B.rank i ≠ B.rank j := by
      intro eq
      exact d ia ((B.unique ix jy eq).symm ▸ jb)
    have ll : B.L a ≠ B.L b := distinct x z (by simp [roots]) (by simp [roots])
    have rr : B.R a ≠ B.R b := distinct y t (by simp [roots]) (by simp [roots])
    have rl : B.R a ≠ B.L b := distinct y z (by simp [roots]) (by simp [roots])
    refine ⟨by omega,?_⟩
    by_contra bad
    have alt : Alternates (origin w) a b :=
      ⟨(B.sorted _ x _ z).mpr (show B.L a < B.L b by omega),
       (B.sorted _ z _ y).mpr (show B.L b < B.R a by omega),
       (B.sorted _ y _ t).mpr (show B.R a < B.R b by omega)⟩
    exact f.marker_pages cap tail m n alt (g.trans h.symm)

theorem layer_bound (cap : Isolated w) (tail : Tailed w s) (f : Fold w) (u : Bool) :
    (B.layer f u).card * p ≤ B.sites.card := by
  rw [← Nat.sub_zero B.sites.card]
  apply (B.nested cap tail f u).count
  exact fun _ ha => ⟨Nat.zero_le _, B.bounded _ (B.info ha).2.2.1⟩

theorem inner_bound (cap : Isolated w) (tail : Tailed w s) (f : Fold w) :
    (B.inner f).card * p ≤ 2 * B.sites.card := by
  have part : (B.layer f true).card + (B.layer f false).card = (B.inner f).card := by
    simpa only [layer,Bool.not_eq_true] using
      (card_filter_add_card_filter_not (s := B.inner f) (fun a => f.page a = true))
  rw [← part,Nat.add_mul]
  have := B.layer_bound cap tail f true
  have := B.layer_bound cap tail f false
  omega

theorem covered (cap : Isolated w) (tail : Tailed w s) (f : Fold w) :
    ((B.inner f).biUnion roots).card * p ≤ 4 * B.sites.card := by
  have bd := card_biUnion_le_card_mul (B.inner f) roots 2 (by
    intro a _
    simpa only [roots,card_singleton] using
      card_insert_le (root w a.1) ({root w a.2} : Finset (Idx w)))
  have h := Nat.mul_le_mul_right p bd
  rw [Nat.mul_comm _ 2,Nat.mul_assoc] at h
  have := B.inner_bound cap tail f
  omega

end Bank
end TriAPX
