module

public import CubicHP.OctetRows
public import CubicHP.OctetGaps

/-! Choose a drawing for eight contacts. The middle primary spacing
is measured separately when both outer runs have length at least 7. -/
@[expose] public section
namespace CubicHP.Ratio.Octet
open Elastic Weave LocalPlan

abbrev Table := ℕ → ℕ → ℕ

def read (t : Table) (picks : List (ℕ × ℕ)) (i : ℕ) :=
  let s := picks[i]?.getD (0,0)
  t s.1 s.2

def path (a c : ℕ) (t : Table) : Line :=
  if 7 ≤ a ∧ 7 ≤ c then
    if t 2 0 = t 1 0+2 then Elastic.draw oct0 (read t picks0)
    else Elastic.draw oct1 (read t picks1)
  else if 6 ≤ c then Elastic.draw oct2 (read t picks2)
  else Elastic.draw oct3 (read t picks3)

variable {z i : ℕ} {c : Timing}

theorem path_ok (p : c.Triple z i) (s : c.octet i) :
    Template false false false (c.gap i) (c.observed i) 8
      (path (c.between i 0) (c.between i 2) (c.stamp i)) := by
  have A := p.block (j := 0) (by decide)
  have B := p.block (j := 1) (by decide)
  have C := p.block (j := 2) (by decide)
  simp only [Timing.octet] at s
  unfold path
  split
  · have l : Enough (c.between i 0) (c.tight i 0) 7 := .inl (by omega)
    have r : Enough (c.between i 2) (c.tight i 2) 7 := .inl (by omega)
    split
    · apply verified oct0_ok
      refine Chain.stamps (by exact p.first) (by exact p.finish) ?_
      exact ⟨A.lead 3 (by decide) (by omega), A.mid 3 4 (by decide) (by decide) (by omega),
        A.mid 4 5 (by decide) (by decide) (by omega), A.mid 5 6 (by decide) (by decide) (by omega),
        A.tail 6 7 (by decide) (by decide) l, B.exactTwo (by assumption),
        C.lead 2 (by decide) (by omega), C.mid 2 3 (by decide) (by decide) (by omega),
        C.mid 3 5 (by decide) (by decide) (by omega), C.tail 5 7 (by decide) (by decide) r,
        trivial⟩
    apply verified oct1_ok
    refine Chain.stamps (by exact p.first) (by exact p.finish) ?_
    exact ⟨A.lead 4 (by decide) (by omega), A.mid 4 5 (by decide) (by decide) (by omega),
      A.tail 5 7 (by decide) (by decide) l, B.longMiddle (by assumption),
      C.lead 2 (by decide) (by omega), C.mid 2 3 (by decide) (by decide) (by omega),
      C.mid 3 4 (by decide) (by decide) (by omega), C.mid 4 5 (by decide) (by decide) (by omega),
      C.tail 5 7 (by decide) (by decide) r,trivial⟩
  split
  · have l : Enough (c.between i 0) (c.tight i 0) 4 := by
      unfold Enough
      by_cases e : 4 ≤ c.between i 0
      · exact .inl e
      right
      rcases s with _|_|_|⟨_,u,_⟩|_ <;> first | omega | exact ⟨by omega,u⟩
    apply verified oct2_ok
    refine Chain.stamps (by exact p.first) (by exact p.finish) ?_
    exact ⟨A.lead 3 (by decide) (by omega), A.tail 3 4 (by decide) (by decide) l,
      B.lead 3 (by decide) (by omega), B.mid 3 5 (by decide) (by decide) (by omega),
      B.tail 5 6 (by decide) (by decide) (.inl (by omega)),
      C.lead 2 (by decide) (by omega), C.mid 2 3 (by decide) (by decide) (by omega),
      C.mid 3 4 (by decide) (by decide) (by omega),
      C.tail 4 6 (by decide) (by decide) (.inl (by omega)),trivial⟩
  have r : Enough (c.between i 2) (c.tight i 2) 4 := by
    unfold Enough
    by_cases e : 4 ≤ c.between i 2
    · exact .inl e
    right
    rcases s with _|_|_|_|⟨_,u,_⟩ <;> first | omega | exact ⟨by omega,u⟩
  apply verified oct3_ok
  refine Chain.stamps (by exact p.first) (by exact p.finish) ?_
  exact ⟨A.lead 3 (by decide) (by omega), A.mid 3 4 (by decide) (by decide) (by omega),
    A.mid 4 5 (by decide) (by decide) (by omega),
    A.tail 5 6 (by decide) (by decide) (.inl (by omega)),
    B.lead 3 (by decide) (by omega), B.mid 3 4 (by decide) (by decide) (by omega),
    B.tail 4 6 (by decide) (by decide) (.inl (by omega)),
    C.lead 2 (by decide) (by omega), C.tail 2 4 (by decide) (by decide) r,trivial⟩

end CubicHP.Ratio.Octet
