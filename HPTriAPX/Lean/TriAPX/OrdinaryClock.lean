module
public import TriAPX.Ordinary

/-! Use the positions in the full padded word. The clock for a local
sliding unit differs from this one only by a common translation. -/
@[expose] public section
namespace TriAPX.Slots.Ordinary
variable {k : ℕ} {α : Type} [Fintype α] {B : Triples α} (U : Ordinary B k)

def beginH (i : Fin (8*k)) := B.firstH (U.I.key (owner i))
def endH (i : Fin (8*k)) := B.lastH (U.I.key (owner i))

theorem translated (i : Fin (8*k)) :
    (U.beginH i : ℤ) = U.I.lo.val + (U.A.frameText.pos (owner i) : ℤ) := by
  have h := U.I.place (owner i)
  rw [U.forward,ite_eq_right (by decide)] at h
  unfold beginH Triples.firstH Triples.Insert.lo
  simp only
  omega

theorem contained (i : Fin (8*k)) :
    U.I.lo.val ≤ U.beginH i ∧ U.beginH i ≤ U.endH i ∧ U.endH i ≤ U.I.hi.val := by
  have t := U.translated i
  have l := U.A.frameText.stop (owner i)
  have e := U.I.width
  change _ ∧ _ ∧ U.beginH i + 4 * B.tag (U.I.key (owner i)) + 6 ≤ _
  rw [U.I.tag]
  refine ⟨by omega,B.full_span _,by omega⟩

theorem compare (i : Fin (8*k)) :
    (U.beginH i : ℤ) = U.I.lo.val + U.A.first i - U.A.S.K ∧
    (U.endH i : ℤ) = U.I.lo.val + U.A.last i - U.A.S.K := by
  have g : (U.beginH i : ℤ) = U.I.lo.val + U.A.first i - U.A.S.K := by
    rw [U.translated]
    unfold Outer.first Outer.frameText Outer.slideText
    rw [U.A.position,U.A.position]
    unfold Outer.tick Outer.offset
    have p := U.A.S.down
    have e := (U.A.lead_length (l := U.A.S.K) p.le p.le).1
    have j := (U.A.lead_length (l := 2*U.A.S.K) (by omega) p.le).1
    rw [e,j]
    omega
  refine ⟨g,?_⟩
  change ((U.beginH i + 4*B.tag (U.I.key (owner i)) + 6 : ℕ) : ℤ) = _
  rw [U.I.tag,Outer.last]
  have : U.A.frameText.tag (owner i) = U.A.slideText.tag (owner i) := rfl
  rw [this]
  omega

theorem separated {i j : Fin (8*k)} (h : i < j) : U.endH i + 3 ≤ U.beginH j := by
  have := U.A.visit_order h
  have := (U.compare i).2
  have := (U.compare j).1
  omega

theorem difference {i j : Fin (8*k)} (h : i.val+1 = j.val) :
    (U.beginH j : ℤ) - U.endH i = U.A.elapsed j.val (by omega) j.isLt := by
  rw [(U.compare j).1,(U.compare i).2,←U.A.across h]
  omega

end TriAPX.Slots.Ordinary
