module

public import CubicHP.Winnings

/-! Count the union of the three disjoint contact families and
reduce the mixed construction to local drawings and their timing. -/
@[expose] public section
namespace CubicHP.Ratio
open Arm Circle
noncomputable section

namespace Weave.Belt
variable {c : Belt} {xs ys : Tags} {w : Word} {a : ℕ}

def invert (c : Belt) (x : Edge) : Edge := (c.e-x.2,c.e-x.1)

theorem Marked.score (h : c.Marked w a xs ys) {m k : ℕ}
    (f : Wins (c.front.path c.n false) c.a (letter w a) m)
    (b : Wins (c.back.path c.n true) (c.back.span c.n) (fun j => letter w a (c.e-j)) k) :
    3*(c.n-3) + m + k ≤ h.fold.score := by
  obtain ⟨A,fa,ha⟩ := f
  obtain ⟨B,fb,hb⟩ := b
  have t := h.sizes
  have g := h.exact_length
  have span (x : Edge) (hx : x ∈ B.image c.invert) : c.d ≤ x.1 ∧ x.2 ≤ c.e := by
    obtain ⟨y,r,rfl⟩ := Finset.mem_image.mp hx
    have := (hb _ r).bound
    exact ⟨show c.d ≤ c.e-y.2 by unfold e; omega,Nat.sub_le _ _⟩
  have inj : Set.InjOn c.invert (B : Set Edge) := by
    rintro ⟨i,j⟩ hi ⟨u,v⟩ hv z
    obtain ⟨q,r,_,_,_⟩ := hb _ hi
    obtain ⟨s,p,_,_,_⟩ := hb _ hv
    simp only [invert,e,Prod.mk.injEq] at z q r s p ⊢
    omega
  have left : Disjoint c.bridges A := by
    apply Finset.disjoint_left.mpr
    intro x u v
    have := h.bridge_span u
    have := (ha _ v).bound
    omega
  have right : Disjoint (c.bridges ∪ A) (B.image c.invert) := by
    apply Finset.disjoint_left.mpr
    intro x u v
    have := span _ v
    rcases Finset.mem_union.mp u with r|r
    · have := h.bridge_span r
      omega
    obtain ⟨q,p,_,_,_⟩ := ha _ r
    omega
  apply le_trans _ (unroll_score h.cycle h.start ((c.bridges ∪ A) ∪ B.image c.invert) ?_)
  · rw [Finset.card_union_of_disjoint right,Finset.card_union_of_disjoint left,
      h.bridge_count,Finset.card_image_iff.mpr inj]
    omega
  intro x hx
  rcases Finset.mem_union.mp hx with u|u
  · rcases Finset.mem_union.mp u with r|r
    · exact h.bridge r
    obtain ⟨q,p,y,z,v⟩ := ha _ r
    refine ⟨by omega,p,by omega,y,z,?_⟩
    rwa [first (by omega),first q]
  obtain ⟨y,r,rfl⟩ := Finset.mem_image.mp u
  obtain ⟨q,p,z,u,v⟩ := hb _ r
  have d : c.back.span c.n < c.e := by unfold e; omega
  change Contact w a c.path (c.e-y.2) (c.e-y.1)
  refine ⟨by omega,by omega,by omega,u,z,?_⟩
  rw [h.reverse q,h.reverse (by omega)]
  exact adj_symm v

structure Paid (c : Belt) (w : Word) (a : ℕ) (xs ys : Tags) : Prop
    extends Marked c w a xs ys where
  payA : Pays c.front c.n false (letter w a) (Shift.earned c.n xs ys)
  payB : Pays c.back c.n true (fun j => letter w a (c.e-j)) (Shift.earned c.n ys xs)

theorem Paid.guarantee (p : c.Paid w a xs ys) :
    3*c.n + Shift.earned c.n xs ys + Shift.earned c.n ys xs ≤ p.fold.score + 547 := by
  obtain ⟨m,m1,m2⟩ := p.front.collect p.payA
  obtain ⟨k,k1,k2⟩ := p.back.collect p.payB
  have := p.score m2 k2
  omega

end Weave.Belt

open LocalPlan Weave

/-- Only local step, containment and contact proofs are requested
of the drawings. The cycle and score are checked by the assembly. -/
def MixedDrawings : Prop :=
  ∃ m : Solver, Cost.Program m ∧ ∀ w, cutoff ≤ minority w →
    ∃ (c : Belt) (a : ℕ), c.n = 8*groups w ∧
      ∃ p : c.Paid w a (front w) (back w), m w = p.fold

theorem MixedDrawings.realize (u : MixedDrawings) : MixedWalk := by
  obtain ⟨m,t,v⟩ := u
  refine ⟨m,t,fun w k => ?_⟩
  obtain ⟨c,a,e,p,q⟩ := v w k
  have g := p.guarantee
  rw [e] at g
  rw [q,reward]
  omega

theorem drawings_suffice (mixed : MixedDrawings) (circular : CircularWalk) : Target :=
  walks_suffice mixed.realize circular

end
end CubicHP.Ratio
