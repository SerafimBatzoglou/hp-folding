module

public import FccHP.Clocked

/-! Local-to-global averaging. A recipient includes the direction of
the axis. Other frame data can be chosen from a single sender. -/
@[expose] public section
namespace FccHP

theorem mass_bound {α β : Type} (A : Finset α) (B : Finset β) (rel : α → β → Prop)
    [∀ i j, Decidable (rel i j)] {m n : ℕ}
    (out : ∀ i ∈ A, m ≤ (B.filter (rel i)).card)
    (inc : ∀ j ∈ B, (A.filter fun i => rel i j).card ≤ n) :
    A.card * m ≤ B.card * n := by
  calc
    _ = ∑ _i ∈ A, m := by rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
    _ ≤ ∑ i ∈ A, ∑ j ∈ B, if rel i j then 1 else 0 := by
      apply Finset.sum_le_sum
      intro i h
      rw [Finset.sum_boole,Nat.cast_id]
      exact out i h
    _ = ∑ j ∈ B, ∑ i ∈ A, if rel i j then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _j ∈ B, n := by
      apply Finset.sum_le_sum
      intro j h
      rw [Finset.sum_boole,Nat.cast_id]
      exact inc j h
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]

namespace Fold
variable {w : Word} {f : Fold w} {N k M J : ℕ} {i : Idx w}
open Rising

def Sends (f : Fold w) (N k M J : ℕ) (i : Idx w) (r : Site × Site) :=
  (∃ d p q l u, f.Bounded (f.pos i) d r.2 p q N k M l u) ∧
  ∃ j : ℤ, Small J j ∧ r.1 = f.pos i + j • r.2

open scoped Classical in
theorem sends_many (space : Room N M J)
    (chart : ∃ d v p q l u, f.Bounded (f.pos i) d v p q N k M l u) :
    2*J+1 ≤ ((f.black ×ˢ dirs).filter (f.Sends N k M J i)).card := by
  obtain ⟨d,v,p,q,l,u,a⟩ := chart
  let g := fun j : ℤ => (f.pos i + j • v,v)
  have sz : (Finset.Icc (-(J : ℤ)) J).card = 2*J+1 := by rw [Int.card_Icc]; omega
  rw [← sz]
  apply Finset.card_le_card_of_injOn g
  · intro j h
    rw [Finset.mem_coe,Finset.mem_Icc] at h
    have m : Deep N 0 := by have := space.rows; unfold Deep; omega
    have s : Small N j := by have := space.axial; unfold Small; omega
    have black := (a.toRising.center_point m a.toStrip.origin_marker s).1.1
    rw [a.axis_site] at black
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨black,a.slab.frame.axis⟩,
      ⟨d,p,q,l,u,a⟩,j,h,rfl⟩
  · intro j _ s _ e
    have eq : f.pos i+j • v = f.pos i+s • v := congrArg Prod.fst e
    rw [← a.axis_site,← a.axis_site] at eq
    exact (a.slab.frame.grid_eq eq).2.1

open scoped Classical in
theorem receives_few (space : Room N M J) {S : Finset (Idx w)}
    (bad : ∀ i ∈ S, ¬ f.Clocked N k M J i) (r : Site × Site) :
    (S.filter fun i => f.Sends N k M J i r).card ≤ tipCost M := by
  let I := S.filter fun i => f.Sends N k M J i r
  by_cases h : I.Nonempty
  · obtain ⟨i,mi⟩ := h
    obtain ⟨_,⟨d,p,q,l,u,a⟩,j,hj,eq⟩ := Finset.mem_filter.mp mi
    obtain ⟨F,cost,good⟩ := a.local_clock space
    apply le_trans _ cost
    apply Finset.card_le_card
    intro b mb
    obtain ⟨s,_,t,ht,e⟩ := Finset.mem_filter.mp mb
    have mem : b ∈ centers f (f.pos i) d r.2 p l 0 (-2*J) (2*J) := by
      refine centers_mem.mpr ⟨j-t,Finset.mem_Icc.mpr (by unfold Small at hj ht; omega),?_⟩
      rw [a.axis_site,sub_zsmul,← add_assoc,← eq,e]; abel
    exact Classical.byContradiction (fun n => bad b s (good b mem n))
  · have e := Finset.not_nonempty_iff_eq_empty.mp h
    change I.card ≤ _
    rw [e,Finset.card_empty]
    exact Nat.zero_le _

end Fold
end FccHP
