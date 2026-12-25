module
public import TriAPX.ChosenPhase

/-! Work in units of one cell step M/100. A full disk is at least
one step clear of the nominal bottom of its gate. A release is inside. -/
@[expose] public section
namespace TriAPX.Formula
open Patch.Dimensions
variable {v n : ℕ} (F : Formula v n) (a : Assignment v)

def edge (bit : Bool) : ℤ := if bit then 0 else -100
def outside (bit : Bool) (d : ℤ) := d+1 ≤ edge bit ∨ edge bit+101 ≤ d
def interior (bit : Bool) (d : ℤ) := edge bit+25 ≤ d ∧ d ≤ edge bit+75

private theorem literalOutside (b s : Bool) (k l : Fin 3) (ok : k = l → b = s) :
    outside b (literalOffset k s - 100*(2*(l.val : ℤ))) := by
  by_cases h : k = l
  · subst l
    rw [ok rfl]
    cases s <;> simp [outside,edge,literalOffset] <;> omega
  cases b <;> cases s <;> simp [outside,edge,literalOffset] <;> omega

private theorem advancingOutside (b : Fin 2) (j : Fin 23) (l : Fin 3) :
    outside true (advanceOffset b j - 100*(2*(l.val : ℤ))) := by
  simp only [outside,edge,ite_true,advanceOffset]
  omega

theorem full {u : Request n} (h : F.skip a u = false) :
    outside (F.columnBit a (F.owner u)) (F.delta a u) := by
  rcases u with ⟨i,(k|⟨b,j⟩)|⟨b,j⟩⟩
  · apply literalOutside (a ((F i).atLit k).index) ((F i).atLit k).positive k ((F i).pick a)
    intro eq
    subst k
    by_cases p : (F i).trueAt a
    · exact (F i).chosen a p
    have e := ((F i).fallback a p).1
    rw [e] at h
    have t : F.skip a (lead i) = true := by simp [skip,lead,p]
    exact absurd t (by rw [show F.skip a (lead i) = false from h]; decide)
  · exact advancingOutside b j ((F i).pick a)
  exact Or.inl le_rfl

theorem omitted {u : Request n} (h : F.skip a u = true) :
    interior (F.columnBit a (F.owner u)) (F.delta a u) := by
  obtain ⟨i,t⟩ := u
  obtain ⟨eq,p⟩ := (F.skip_iff a _).mp h
  change (i,t) = (i,.inl (.inl 0)) at eq
  have e := (Prod.mk.inj eq).2
  subst t
  have fail : ¬(F i).trueAt a := (Finset.mem_filter.mp p).2
  obtain ⟨k,z⟩ := (F i).fallback a fail
  change interior (a ((F i).atLit 0).index)
    (literalOffset 0 ((F i).atLit 0).positive - 100*(2*(((F i).pick a).val : ℤ)))
  rw [k]
  unfold Literal.trueAt at z
  generalize ((F i).atLit 0).positive = s at *
  generalize a ((F i).atLit 0).index = b at *
  unfold interior
  cases b <;> cases s <;> first | contradiction | decide +kernel

end TriAPX.Formula
