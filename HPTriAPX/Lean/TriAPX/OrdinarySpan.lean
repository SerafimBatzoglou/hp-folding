module
public import TriAPX.OrdinaryClock

/-! Consecutive rows in the full spelling. A row consists of k visits
in increasing time, even when the strip indices run backwards. -/
@[expose] public section
namespace TriAPX.Slots.Ordinary
open Family
variable {k : ℕ} {α : Type} [Fintype α] {B : Triples α} (U : Ordinary B k)

def firstIx (j : Fin 8) : Fin (8*k) :=
  ⟨j.val*k,Nat.mul_lt_mul_of_pos_right j.isLt U.A.live⟩

def lastIx (j : Fin 8) : Fin (8*k) :=
  ⟨j.val*k+k-1,by
    have g := Nat.mul_le_mul_right k (show j.val+1 ≤ 8 by omega)
    have := U.A.live
    rw [Nat.add_mul,one_mul] at g
    omega⟩

def span (j : Fin 8) : Segment := ⟨U.beginH (U.firstIx j),U.endH (U.lastIx j)⟩

theorem ordered {i j : Fin 8} (h : i < j) : (U.span i).hi < (U.span j).lo := by
  have g := Nat.mul_le_mul_right k (show i.val+1 ≤ j.val from h)
  have := U.A.live
  rw [Nat.add_mul,one_mul] at g
  have q := U.separated (i := U.lastIx i) (j := U.firstIx j)
    (by apply Fin.mk_lt_mk.mpr; omega)
  change U.endH (U.lastIx i) < U.beginH (U.firstIx j)
  omega

theorem span_bounds (j : Fin 8) :
    U.I.lo.val ≤ (U.span j).lo ∧ (U.span j).lo ≤ (U.span j).hi ∧
    (U.span j).hi ≤ U.I.hi.val := by
  refine ⟨(U.contained _).1,?_,(U.contained _).2.2⟩
  have h : U.firstIx j ≤ U.lastIx j := by
    have := U.A.live
    apply Fin.mk_le_mk.mpr
    omega
  change U.beginH (U.firstIx j) ≤ U.endH (U.lastIx j)
  rcases h.eq_or_lt with e|e
  · rw [e]; exact (U.contained _).2.1
  have := U.separated e
  have := U.contained (U.firstIx j)
  have := U.contained (U.lastIx j)
  omega

theorem inside (d : Fin 4) (v : Bool) (i : Fin k) :
    (U.span (row d v)).lo ≤ B.firstH (U.key d v i) ∧
    B.lastH (U.key d v i) ≤ (U.span (row d v)).hi := by
  let j := row d v
  have g : U.firstIx j ≤ time d i v := Nat.le_add_right _ _
  have t : time d i v ≤ U.lastIx j := by
    apply Fin.mk_le_mk.mpr
    unfold j
    split <;> omega
  change U.beginH (U.firstIx j) ≤ B.firstH (U.I.key (physical d i,v)) ∧
    B.lastH (U.I.key (physical d i,v)) ≤ U.endH (U.lastIx j)
  rw [←decode]
  change U.beginH _ ≤ U.beginH (time d i v) ∧ U.endH (time d i v) ≤ U.endH _
  constructor
  · rcases g.eq_or_lt with e|e
    · rw [e]
    have := U.separated e
    have := U.contained (U.firstIx j)
    omega
  rcases t.eq_or_lt with e|e
  · rw [e]
  have := U.separated e
  have := U.contained (U.lastIx j)
  omega

end TriAPX.Slots.Ordinary
