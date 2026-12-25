module

public import SquareFold.PriorPrize

/-! Recover the two unique windows of an ordinary offer from its
center and its partner. The lookup uses only lists and equality
of signed positions. A single gain function works at both priorities. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

def byKey (key : Window → Option ℤ) (z : ℤ) (L : List Window) :=
  L.find? fun t => decide (key t = some z)

theorem lookup_key {key : Window → Option ℤ} {z : ℤ} {L : List Window} {t : Window}
    (n : (L.filterMap key).Nodup) (i : t ∈ L) (e : key t = some z) :
    byKey key z L = some t := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    rcases List.mem_cons.mp i with rfl|m
    · simp [byKey,e]
    rw [List.filterMap_cons] at n
    have b : (L.filterMap key).Nodup ∧ key a ≠ some z := by
      cases u : key a with
      | none => simp [u] at n; exact ⟨n,by simp⟩
      | some y =>
        rw [u] at n
        obtain ⟨s,r⟩ := List.nodup_cons.mp n
        exact ⟨r,fun q => s (List.mem_filterMap.mpr ⟨t,m,e.trans q.symm⟩)⟩
    simpa [byKey,List.find?_cons,b.2] using ih b.1 m

def keyX (t : Window) := some t.1.slot.center
def keyY (t : Window) := t.1.slot.partner

structure Unique (R : ReadingZ) : Prop where
  x : ((windows R).filterMap keyX).Nodup
  y : ((windows R).filterMap keyY).Nodup

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)

theorem unique_reading (rev : Bool) : Unique (reading d h rev) := by
  let R := reading d h rev
  obtain ⟨a,_,b,_⟩ := inventories (apart_tips d rev)
  have c := center_perm R
  have p := partner_perm R
  rw [show R.order = _ from tip_order d h rev] at c p
  constructor
  · have e : (windows R).filterMap keyX = R.cells.map (Slot.center ∘ Cell.slot) := by
      rw [← now R,List.map_map]
      exact congrFun (List.filterMap_eq_map (f := fun t : Window => t.1.slot.center)) _
    exact e.symm ▸ c.nodup_iff.mpr a
  · have e : (windows R).filterMap keyY = R.cells.filterMap (Slot.partner ∘ Cell.slot) := by
      rw [← now R,List.filterMap_map]
      rfl
    exact e.symm ▸ p.nodup_iff.mpr b

def award (S T : Finset ℤ) (R U : ReadingZ) (x y : ℤ) :=
  opt (prize S T U) (byKey keyX x (windows R)) (byKey keyY y (windows U))

theorem award_eq {S T : Finset ℤ} {R U : ReadingZ} {x y : Window} {z : ℤ}
    (a : Unique R) (b : Unique U) (i : x ∈ windows R) (j : y ∈ windows U)
    (e : y.1.slot.partner = some z) :
    award S T R U x.1.slot.center z = prize S T U x y := by
  rw [award,lookup_key a.x i rfl,lookup_key b.y j e]
  rfl

theorem award_positive {S T : Finset ℤ} {R U : ReadingZ} {x y : ℤ}
    (a : 0 < award S T R U x y) : x-2 ∈ S := by
  unfold award at a
  cases e : byKey keyX x (windows R) with
  | none => rw [e] at a; exact (lt_irrefl _ a).elim
  | some t =>
    have k : keyX t = some x := of_decide_eq_true (List.find?_some
      (p := fun v => decide (keyX v = some x)) e)
    have m : t.1.slot.center = x := Option.some.inj k
    rw [e] at a
    cases f : byKey keyY y (windows U) with
    | none => rw [f] at a; exact (lt_irrefl _ a).elim
    | some v =>
      rw [f] at a
      change 0 < prize S T U t v at a
      by_contra n
      have u : ¬ eligible S t.1 := by
        intro i
        exact n (m ▸ SquareFold.Units.start (of_decide_eq_true i).1)
      simp [prize,early,u] at a

def lookupRule (S T : Finset ℤ) (R U : ReadingZ) : Gains := fun m =>
  if m.insertion then 0 else
    if m.centerLeft then award S T R U m.center m.tip
    else award T S U R m.center m.tip

def rule := lookupRule (X false A) (X true A) (reading d h false) (reading d h true)

theorem allowed : Allowed A (rule d h) := by
  intro m i
  unfold rule lookupRule at i
  cases e : m.insertion <;> rw [e] at i
  · refine ⟨rfl,?_⟩
    cases f : m.centerLeft <;> rw [f] at i <;> exact award_positive i
  contradiction

end SquareFold.Prior
