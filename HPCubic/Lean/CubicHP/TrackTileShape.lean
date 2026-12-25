module

public import CubicHP.TrackJoinTime

/-! Partition the four actual catalogues by the number of edited
gaps. The last group can add a dummy on a long final gap. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Opt

def settled : List ℕ := [1,2,3,4,5,6,120,121,122,144,145,146]
def pairs : List ℕ :=
  [88,89,90,91,92,93,94,95,96,97,98,99,101,102,103,104,105,107,108,109,110,
   112,113,114,115,116,117,123,124,125,126,127,128,129,130,131,132,133,136,137,
   140,150,151,155,156,158,159,160,161]
def triples : List ℕ := [7,8,118,119,134,135,138,139,143,152,154]
def flexible : List ℕ := [100,148,149]
def fixedCodes := pairs ++ triples ++ flexible

def Shape (k n : ℕ) :=
  let r := recipe k
  r.anchor = 0 ∧
  ((k ∈ pairs ∧ n = r.killed+2 ∧ r.padLong = false) ∨
   (k ∈ triples ∧ n = r.killed+3 ∧ r.padLong = false) ∨
   (k ∈ flexible ∧ n = 3 ∧ r.deleted = [1] ∧ r.padLong = true ∧ r.direct = false))

instance (k n : ℕ) : Decidable (Shape k n) := by unfold Shape; dsimp only; infer_instance

def checkShape (p : Pattern) :=
  decide (p.tag ∈ settled ∨ (p.wait = false ∧ Shape p.tag p.tests.length))

theorem counts : pairs.length = 49 ∧ triples.length = 11 ∧ flexible.length = 3 ∧
    fixedCodes.length = 63 ∧ (settled ++ fixedCodes).Nodup := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem catalogue_shape (l h : Bool) :
    (catalogue l h).all checkShape ∧
    (catalogue l h).length = 75 ∧
    (settled ++ fixedCodes).all (fun k => (catalogue l h).any (fun p => p.tag == k)) := by
  cases l <;> cases h <;> decide +kernel

namespace Job
noncomputable section

structure Tile (d : Job) : Prop where
  compact : d.Compact
  anchor : d.op.rule.anchor = 0
  codes : d.op.code ∈ fixedCodes
  bounds : d.width = 2 ∨ d.width = 3
  shape :
    (d.op.code ∈ pairs ∧ d.width = 2 ∧ d.op.rule.padLong = false) ∨
    (d.op.code ∈ triples ∧ d.width = 3 ∧ d.op.rule.padLong = false) ∨
    (d.op.code ∈ flexible ∧ d.width = 2+d.op.long.toNat ∧ d.op.width = 3 ∧
      d.op.rule.deleted = [1] ∧ d.op.rule.padLong = true ∧ d.op.rule.direct = false)

variable {d : Job}

theorem Core.tile (h : d.Core) (s : d.Compact) (a : ¬d.FrontPad) (b : ¬d.RearPad) :
    d.Tile := by
  have t : d.op.code ∉ settled := by
    have := s.fixed
    have v := s.multi
    have := h.other
    unfold Lead at v
    unfold FrontPad at a
    unfold RearPad at b
    simp only [settled,List.mem_cons,List.not_mem_nil,or_false]
    omega
  obtain ⟨p,m,v,e⟩ := h.known.pattern
  have test := of_decide_eq_true (List.all_eq_true.mp (catalogue_shape _ _).1 p m)
  rw [← e] at test
  obtain ⟨u,g⟩ := test.resolve_left t
  rw [valid,u] at v
  rw [(scan_exact v).trans h.known.size] at g
  have k : d.op.rule.anchor = 0 := g.1
  have size : d.group.length = d.op.width - d.op.rule.killed + d.op.rule.added d.op.long :=
    (h.known.batch.valid.slots d.base d.owner).1
  have w := s.full
  have z := s.lower
  have := s.upper
  unfold Recipe.added at size
  refine ⟨s,k,?_,by omega,?_⟩
  · simp only [fixedCodes,List.mem_append]
    rcases g.2 with q|q|q
    · exact .inl (.inl q.1)
    · exact .inl (.inr q.1)
    exact .inr q.1
  change d.op.rule.anchor = 0 ∧
    ((d.op.code ∈ pairs ∧ d.op.width = d.op.rule.killed+2 ∧ d.op.rule.padLong = false) ∨
    (d.op.code ∈ triples ∧ d.op.width = d.op.rule.killed+3 ∧ d.op.rule.padLong = false) ∨
    (d.op.code ∈ flexible ∧ d.op.width = 3 ∧ d.op.rule.deleted = [1] ∧
      d.op.rule.padLong = true ∧ d.op.rule.direct = false)) at g
  rcases g.2 with ⟨f,y,r⟩|⟨f,y,r⟩|⟨f,y,j,r,i⟩
  · simp only [r,Bool.false_and,Bool.toNat_false] at size
    exact .inl ⟨f,by omega,r⟩
  · simp only [r,Bool.false_and,Bool.toNat_false] at size
    exact .inr (.inl ⟨f,by omega,r⟩)
  simp only [r,Bool.true_and,Recipe.killed,j,List.length_cons,List.length_nil] at size
  exact .inr (.inr ⟨f,by omega,y,j,r,i⟩)

end
end Job
end CubicHP.Ratio.Frontier.Interval.Edit
