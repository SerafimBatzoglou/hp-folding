module
public import TriAPX.LocalPair

/-! The four prescribed pairs of a test or gate occurrence.
A and B are nested. The crossing path A,C,D,B works unchanged
when the spelling is reversed. -/
@[expose] public section
namespace TriAPX
open Finset

structure LocalUnit (w : Word) where
  lo : Idx w
  hi : Idx w
  pair : Fin 4 → LocalPair w
  span : ∀ i, lo.val ≤ (pair i).u.val ∧ (pair i).v.val ≤ hi.val
  before : (pair 0).u.val < (pair 1).u.val
  after : (pair 1).v.val < (pair 0).v.val
  ac : (pair 0).crosses (pair 2)
  cd : (pair 2).crosses (pair 3)
  db : (pair 3).crosses (pair 1)

namespace LocalUnit
variable {w : Word} {f : Fold w} {s : ℕ} (U : LocalUnit w)

abbrev A := U.pair 0
abbrev B := U.pair 1

def good (f : Fold w) := ∀ i, ((U.pair i).pool f).Nonempty

instance (f : Fold w) : Decidable (U.good f) := by unfold good; infer_instance

def chooseLink (f : Fold w) (g : U.good f) (i : Fin 4) :=
  pickEdge _ (g i)

theorem link (g : U.good f) (i : Fin 4) :
    U.chooseLink f g i ∈ (U.pair i).pool f ∧
    (U.pair i).select f = some (U.chooseLink f g i) := by
  exact ⟨(pickEdge_spec _ (g i)).1,by rw [LocalPair.select,dite_eq_left (g i)]; rfl⟩

theorem nest (cap : Isolated w) {a b : Edge w} (ha : a ∈ U.A.pool f) (hb : b ∈ U.B.pool f) :
    a.1.val < b.1.val ∧ b.1.val < b.2.val ∧ b.2.val < a.2.val := by
  obtain ⟨_,_,p,q⟩ := U.A.in_blocks ha
  obtain ⟨_,_,l,r⟩ := U.B.in_blocks hb
  obtain ⟨m,x⟩ := mem_filter.mp p
  obtain ⟨n,y⟩ := mem_filter.mp q
  obtain ⟨k,z⟩ := mem_filter.mp l
  obtain ⟨t,u⟩ := mem_filter.mp r
  exact ⟨index_order cap m k (by rw [x,z]; exact U.before),
    index_order cap k t (by rw [z,u]; exact U.B.order),
    index_order cap t n (by rw [u,y]; exact U.after)⟩

def unit (cap : Isolated w) (f : Fold w) (g : U.good f) : ContactPair f :=
  let a := (U.link g 0).1
  let b := (U.link g 1).1
  let h := U.nest cap a b
  ⟨_,_,(U.A.in_blocks a).2.1,(U.B.in_blocks b).2.1,h.1,h.2.1.trans h.2.2,
    fun e => h.2.2.ne (congrArg Fin.val e.symm)⟩

def decode (cap : Isolated w) (f : Fold w) :=
  if g : U.good f then some (U.unit cap f g) else none

theorem decode_iff (cap : Isolated w) : U.good f ↔ ∃ P, U.decode cap f = some P := by
  unfold decode
  split <;> simp_all

structure Captured (P : ContactPair f) : Prop where
  first : P.a ∈ U.A.pool f
  second : P.b ∈ U.B.pool f
  pages : f.page P.a ≠ f.page P.b

theorem decoded (cap : Isolated w) (tail : Tailed w s)
    {P : ContactPair f} (got : U.decode cap f = some P) : U.Captured P := by
  unfold decode at got
  split at got
  · rename_i g
    obtain rfl := Option.some.inj got
    have a := (U.link g 0).1
    have b := (U.link g 1).1
    have c := (U.link g 2).1
    have d := (U.link g 3).1
    have h := U.A.opposed _ cap tail a c U.ac
    have k := (U.pair 2).opposed _ cap tail c d U.cd
    have r := (U.pair 3).opposed _ cap tail d b U.db
    refine ⟨a,b,?_⟩
    change f.page (U.chooseLink f g 0) ≠ f.page (U.chooseLink f g 1)
    cases x : f.page (U.chooseLink f g 2) <;> cases y : f.page (U.chooseLink f g 3) <;>
      rw [x] at h <;> rw [x,y] at k <;> rw [y] at r <;> simp_all
  contradiction

end LocalUnit
end TriAPX
