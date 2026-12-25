module

public import HP3D.SixErrors

/-! The covalent bonds charged in the panels cover every possible subtraction except the discarded margins. The algorithmic turn allowance works on the whole sample. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts Pads
noncomputable section
namespace Sweep

variable {t : Sample} {B L P W w s : ℕ} {f : Bool} {b : Gaps} {F : FaceRows (Fin t.n) t}

def removed (F : FaceRows (Fin t.n) t) (i : Fin t.n) :=
  positives (F.panel i).line.word

theorem positive_route {a : Fin t.n → Fin s} {d : Fin t.n → Bool}
    {I : Finset (Fin t.n)} {i j : Fin t.n} (p : Pads.Route F a w d I b i j) :
    ∑ k ∈ I, removed F k ≤ positives b := by
  induction p with
  | one i =>
    rw [sum_singleton,(Parse.oriented ..).2.1]
    exact le_rfl
  | cons _ _ ne _ _ ih =>
    rw [sum_insert ne,positives_add,positives_add,(Parse.oriented ..).2.1,removed]
    omega

theorem Setup.kept (h : Setup F f B L P W w s b) (i : Fin t.n) :
    B ≤ (F.panel i).line.word.length+4*P ∧ (F.panel i).line.word.length ≤ B := by
  obtain ⟨x,y,g⟩ := (h.ready i).exactRow
  have n := (Parse.oriented (F.panel i).rev (input (F.panel i))).2.2
  have m : (input (F.panel i)).length=L := (t.size_part (F.panel i).fits).trans (h.length i)
  rw [g.1,List.length_append,List.length_append,m] at n
  have := g.flanks (h.ready i).dense
  have := h.dim
  omega

theorem Setup.bonds (h : Setup F f B L P W w s b) :
    t.n*B ≤ Prism.chains F + positives b + 4*(t.n*P) := by
  have e (i : Fin t.n) : B ≤ FaceRows.bonds (F.panel i).line.word + removed F i + 4*P := by
    have := h.kept i
    unfold FaceRows.bonds removed
    omega
  have h₀ := h.scale.shifts
  let a := fun _ : Fin t.n => (⟨0,by omega⟩ : Fin s)
  obtain ⟨_,_,_,_,_,_,rfl,r,_⟩ := h.slots.traverses (h.fits a) h.scale.high
  have k := positive_route r
  have u := sum_le_sum (s:=univ) (fun i _ => e i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    mul_left_comm t.n 4] at u
  rw [Prism.chains,positives_add,positives_add]
  omega

theorem Setup.turns (h : Setup F f B L P W w s b) : Pads.turns F ≤ 25*(t.n*B)+4 := by
  have x (i : Fin t.n) : costAt F i ≤ 25*B := by
    have := (F.panel i).line.cheap
    have := h.kept i
    have := h.dim
    unfold costAt
    omega
  have u := sum_le_sum (s:=univ) (fun i _ => x i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_left_comm t.n 25] at u
  unfold Pads.turns
  omega

end Sweep
end

end Tiles

end HP3D.Profile.Runs
