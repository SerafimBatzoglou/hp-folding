module

public import HP3D.Solo

/-! Two-gap patches. With two longs the ordinary elbow leaves
the central station completely free for another row. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Tier

inductive Duo
  | skip | save | near | localSwap | farSwap | vacate
  deriving DecidableEq

namespace Duo

def accepts (j : Duo) (m n : ℕ) : Prop :=
  2 ≤ m ∧ match j with
  | save | vacate => n = 1
  | near => 0 < n
  | _ => 2 ≤ n

def uses : Duo → List Token
  | skip => full 0 ++ full (1,0)
  | save => [(0,center)] ++ (full 0 ++ full (1,0))
  | near => (full 0 ++ full (0,-1)) ++ (full (1,0) ++ full (1,-1))
  | localSwap => (full 0 ++ full (0,1)) ++ (full (1,0) ++ full (2,0))
  | farSwap => (full 0 ++ full (0,1)) ++ (full (1,0) ++ full (1,1))
  | vacate => ((full 0 ++ full (1,0)) ++ [(0,center)]) ++ [((0,1),center)]

def more (y : ℤ) (p : Pos) : Duo → Finset Site
  | skip => ∅
  | save => {site (knob y (p+(1,0)))}
  | near => {site (knob y (p+(1,-1)))}
  | localSwap | farSwap => {site (knob y (p+(0,1)))}
  | vacate => {site (point y p)}

variable {y : ℤ} {m n : ℕ}

theorem elbow (h : valid y) (x z : ℤ) :
    Elbow (pt (x+side y) y z) (pt x y z) (pt (x-side y) y z)
      (tip x y z) (tip (x-side y) y z) (out y) := by
  have d := Solo.direct h (x-side y) z
  have e := prev_entry (x-side y) z h
  rw [sub_add_cancel] at d e
  have c (j : ℤ) := (pair_out (x:=x) (X:=x-side y) (z:=z) (Z:=z) h).avoid h j z
  exact ⟨oriented_ports x z h,prev_entry x z h,(same_entry _ _ h).symm,Solo.direct h _ _,d,
    (same_entry _ _ h).symm,e,abscissa (by have := side_ne h; omega),c _,c _,c _⟩

theorem empty_middle (h : valid y) (x z : ℤ) (l : 2 ≤ m) (g : 2 ≤ n) :
    let L := pt (x+side y) y z
    let R := pt (x-side y) y z
    Placed [m,n] (edgeZone L R (slot x y z ∪ slot (x-side y) y z)) L R 14 {site L,site R} := by
  have e := elbow h x z
  have u := e.pair.long e.enter e.exit e.different e.clearX e.clearY (m+n+1) (by omega)
  rw [show m+n+1+1 = span [m,n] by simp [span,body]; omega] at u
  exact (endpoints _ u).mono (Set.insert_subset_insert (Set.insert_subset_insert (in_pair h)))
    (by decide) (Subset.refl _)

theorem saved_middle (h : valid y) (x z : ℤ) (l : 2 ≤ m) :
    let L := pt (x+side y) y z
    let R := pt (x-side y) y z
    Placed [m,1] (edgeZone L R ({pt x y z} ∪ (slot x y z ∪ slot (x-side y) y z)))
      L R 14 ({site L,site R} ∪ {site (tip (x-side y) y z)}) := by
  refine ((elbow h x z).repair m 1 (by omega) (by decide)).mono ?_ (by decide) (Subset.refl _)
  rintro c (rfl|rfl|rfl|v)
  · exact .inl rfl
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inl rfl)
  exact .inr (.inr (.inr (in_pair h v)))

theorem axis_two (h : valid y) (x : ℤ) : axis y (x+2) = axis y x - side y - side y := by
  rw [show x+2 = x+1+1 by omega,axis_plus h,axis_plus h]

theorem vacancy (h : valid y) (x z : ℤ) (l : 2 ≤ m) :
    Reposition m 1 (pt (x+side y) y z) (pt x y z) (pt (x-side y) y z)
      (((slot x y z ∪ slot (x-side y) y z) ∪ {pt x y z}) ∪ {pt x y (z-side y)}) := by
  have ne := side_ne h
  have u : outside (slot x y z ∪ slot (x-side y) y z) :=
    (slot_outside _ _ _).union (slot_outside _ _ _)
  refine reposition ((Solo.right_port h x z l).mono Set.subset_union_left le_rfl)
    (vacant_single x z h) (by decide) (abscissa (by omega)) ?_ ?_ ?_ (.inl (.inr rfl))
  · intro q
    have e : x+side y = x := congrFun (Set.mem_singleton_iff.mp q) 0
    omega
  · rintro (v|v)
    · exact u.avoid h _ _ v
    exact abscissa (by omega) v
  rintro p (v|v) d
  · rw [Set.mem_singleton_iff.mp d] at v; exact u.avoid h _ _ v
  have e : z = z-side y := congrFun ((Set.mem_singleton_iff.mp v).symm.trans
    (Set.mem_singleton_iff.mp d)) 2
  omega

theorem physical (h : valid y) (p : Pos) {j : Duo} (l : j.accepts m n) :
    Placed [m,n] (edgeZone (point y (p+(-1,0))) (point y (p+(1,0))) (rent y p j.uses))
      (point y (p+(-1,0))) (point y (p+(1,0))) 14
      ({site (point y (p+(-1,0))),site (point y (p+(1,0)))} ∪ more y p j) := by
  obtain ⟨a,b⟩ := l
  cases j <;> simp only [uses,rent_append,rent_one,rent_full h,land,point,column,knob,more,
    add_zero,Prod.fst_add,Prod.snd_add,axis_minus h,axis_plus h,axis_two h,Finset.union_empty] at *
  · exact empty_middle h _ _ a b
  · subst n
    exact saved_middle h _ _ a
  · refine (upstream _ _ h a b).1.mono (Set.Subset.refl _) (by decide) ?_
    intro q; simp; tauto
  · refine (exchange _ _ h a b (.inl ⟨rfl,rfl⟩)).1.mono (Set.Subset.refl _) (by decide) ?_
    intro q; simp; tauto
  · refine (exchange _ _ h a b (.inr ⟨rfl,rfl⟩)).1.mono (Set.Subset.refl _) (by decide) ?_
    intro q; simp; tauto
  subst n
  refine (vacancy h _ _ a).1.mono (Set.Subset.refl _) (by decide) ?_
  intro q; simp; tauto

end Duo
end
end HP3D.Lower.Patch
