module
public import TriAPX.FormulaCopies

/-! Read a single copy's assignment directly from the common
assignment. A strict average guarantee yields a good copy. -/
@[expose] public section
namespace TriAPX.FormulaCopies
open Finset
variable {t : ℕ} (B : FormulaCopies t) (j : Fin t)

def project (a : Assignment B.vars.size) (c : Fin (B.k j)) : Assignment (B.v j) :=
  fun x => a (B.vars.loc j c x)

def combine (a : ∀ i, Assignment (B.v i)) : Assignment B.vars.size :=
  fun x => let y := B.vars.number.symm x; a y.1 y.2.2

theorem roundTrip (a : ∀ i, Assignment (B.v i)) (c : Fin (B.k j)) :
    B.project j (B.combine a) c = a j := by
  funext x
  unfold project combine CopyIndex.loc
  rw [B.vars.number.symm_apply_apply]

theorem truth (a : Assignment B.vars.size) (c : Fin (B.k j)) (x : Fin (B.m j)) :
    (B.all (B.rows.loc j c x)).trueAt a ↔ (B.F j x).trueAt (B.project j a c) := by
  rw [B.atRow]
  rfl

theorem prefixSat (a : ∀ i, Assignment (B.v i)) (sat : ∀ i, i ≤ j → failures (B.F i) (a i) = ∅)
    (r : Fin B.rows.size) (h : B.rows.level r ≤ j) : (B.all r).trueAt (B.combine a) := by
  obtain ⟨i,c,x,rfl⟩ := B.rows.cover r
  rw [B.rows.same] at h
  rw [B.truth,B.roundTrip]
  by_contra g
  have m : x ∈ failures (B.F i) (a i) := mem_filter.mpr ⟨mem_univ _,g⟩
  rw [sat i h] at m
  exact notMem_empty _ m

def selected (a : Assignment B.vars.size) :=
  failures B.all a ∩ univ.filter fun r => B.rows.level r = j

theorem sumBound (a : Assignment B.vars.size) :
    (∑ c, (failures (B.F j) (B.project j a c)).card) ≤ (B.selected j a).card := by
  let pos := fun u : Σ _c : Fin (B.k j), Fin (B.m j) => B.rows.loc j u.1 u.2
  let S := univ.sigma fun c => failures (B.F j) (B.project j a c)
  have inj : Function.Injective pos := by
    rintro ⟨c,x⟩ ⟨d,y⟩ e
    have g : (c,x) = (d,y) := eq_of_heq (Sigma.mk.inj (B.rows.number.injective e)).2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
    rfl
  have maps : Set.MapsTo pos (↑S) (↑(B.selected j a)) := by
    rintro ⟨c,x⟩ h
    have m := (mem_filter.mp (mem_sigma.mp h).2).2
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun e => m ((B.truth j a c x).mp e)⟩,
      mem_filter.mpr ⟨mem_univ _,B.rows.same j c x⟩⟩
  have u := card_le_card_of_injOn pos maps inj.injOn
  rw [show S.card = _ from card_sigma ..] at u
  exact u

theorem goodCopy {g : ℕ} (a : Assignment B.vars.size)
    (few : g*(B.selected j a).card < B.k j * B.m j) :
    ∃ c, g*(failures (B.F j) (B.project j a c)).card < B.m j :=
  Weights.pick _ ((Nat.mul_le_mul_left g (B.sumBound j a)).trans_lt few)

end TriAPX.FormulaCopies
