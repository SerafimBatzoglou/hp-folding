module
public import TriAPX.ClausePlan

/-! Section 9 soundness conditional solely on static word and incidence
data. The selected contacts, geometry and trial coverage are proved for
the input fold. The level index does not occur in the decoder. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {P : Plan w} {v n p d : ℕ} {L : Level w p} {f : Fold w}

namespace Incidence
variable {W V : Wall w}

def needs (I : Incidence L W V n d) (i : Fin n) : Needs w where
  disk := fun u => ∃ j, L.item j = u ∧ i ∈ I.unit j
  right := fun j => i ∈ I.right j
  left := fun j => i ∈ I.left j

theorem met (I : Incidence L P.W P.V n d) {i : Fin n} (h : i ∉ I.affected f) :
    (I.needs i).Met P f := by
  refine ⟨?_,?_,?_⟩
  · rintro u ⟨j,rfl,m⟩
    by_contra bad
    exact h (mem_union_left _ (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,bad⟩,m⟩))
  · intro j m bad
    exact h (mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨j,bad,m⟩)))
  intro j m bad
  exact h (mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨j,bad,m⟩)))

end Incidence

namespace Plan

/-- Static obligations for one level, independent of the fold. -/
structure Layout (P : Plan w) (X : Variables w v) (F : Formula v n) (p d : ℕ) where
  level : Level w p
  incidence : Incidence level P.W P.V n d
  size : n ≤ P.total
  positive : 1 ≤ d
  density : level.n ≤ 242*n
  clause : ∀ i, ClausePlan P X (F i)
  uses : ∀ i, (clause i).Uses (incidence.needs i)

def decode (P : Plan w) (X : Variables w v) (f : Fold w) :=
  P.U.assignment X P.cap P.odd P.tail P.E P.R P.M f

variable {X : Variables w v} {F : Formula v n}

theorem sound (A : P.Layout X F p d) (f : Fold w) :
    (failures F (P.decode X f)).card*p ≤ (41*deficit f*p + 968*n)*d := by
  have size := A.size
  have guards := P.guards
  apply A.incidence.decode_budget (m := P.m) P.U X F P.cap P.odd P.tail P.sz
    A.positive A.density P.floor.front P.floor.rear (by omega)
  intro cost D got r
  have h := P.scene got (by omega)
  exact ⟨P.front.fits r,P.rear.fits r,
    fun i good => (A.clause i).realize h (A.incidence.met good) (A.uses i)⟩

theorem simultaneous {t : ℕ} {counts : Fin t → ℕ} {F : ∀ i, Formula v (counts i)}
    (A : ∀ i, P.Layout X (F i) p d) (f : Fold w) :
    ∃ a : Assignment v, a = P.decode X f ∧ ∀ i,
      (failures (F i) a).card*p ≤ (41*deficit f*p + 968*counts i)*d :=
  ⟨_,rfl,fun i => sound (A i) f⟩

end Plan
end TriAPX
