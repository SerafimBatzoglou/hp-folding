module

public import CubicHP.TrackLead

/-! All remaining fixed patterns have a complete fragment, even when
they end in an inserted dummy. Only join and delay can still be cut. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Opt
noncomputable section

theorem scan_exact {s : Stream} {ts : List (ℕ → Bool)} (v : scan false ts s) :
    ts.length = s.length := by
  induction ts generalizing s with
  | nil =>
    have e : s = [] := List.isEmpty_iff.mp (show s.isEmpty from v)
    rw [e]; rfl
  | cons a ts ih =>
    obtain ⟨x,u,rfl,_,e⟩ := scan_cons v
    exact congrArg Nat.succ (ih e)

def check_compact (p : Pattern) :=
  let r := recipe p.tag
  let n := p.tests.length
  decide (p.tag ∈ [1,2,3,120,146] ∨
    (p.wait = false ∧ n ≤ 6 ∧ r.killed+2 ≤ n ∧ r.anchor ≤ 1 ∧
      n-r.killed+r.padLong.toNat ≤ r.anchor+3 ∧ 2 ≤ r.bonus))

set_option maxHeartbeats 1000000 in
theorem compact_catalogue (l h : Bool) :
    (catalogue l h).all check_compact := by
  cases l <;> cases h <;> decide +kernel

namespace Job

def Long (d : Job) := d.op.code = 2 ∨ d.op.code = 3
instance (d : Job) : Decidable d.Long := by unfold Long; infer_instance

structure Compact (d : Job) : Prop where
  fixed : 3 < d.op.code
  multi : ¬d.Lead
  full : d.width = d.group.length
  extent : d.op.width ≤ 6
  lower : 2 ≤ d.width
  upper : d.width ≤ d.op.rule.anchor+3
  bound : d.width ≤ 4
  charge : d.localBoard.charge ≤ d.op.rule.gross
  bonus : 2 ≤ d.op.rule.bonus

variable {d : Job}

theorem Core.compact (h : d.Core) (x : ¬d.Lead) (y : ¬d.Long) : d.Compact := by
  obtain ⟨p,m,v,e⟩ := h.known.pattern
  have b : 0 < d.op.code := by rw [e]; exact (fields m).2.1
  have f := h.other
  unfold Lead at x
  unfold Long at y
  have k : d.op.code ∉ [1,2,3,120,146] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have spec : d.op.code ∈ [1,2,3,120,146] ∨
      (p.wait = false ∧ p.tests.length ≤ 6 ∧ d.op.rule.killed+2 ≤ p.tests.length ∧
      d.op.rule.anchor ≤ 1 ∧
      p.tests.length-d.op.rule.killed+d.op.rule.padLong.toNat ≤ d.op.rule.anchor+3 ∧
      2 ≤ d.op.rule.bonus) := by
    rw [Action.rule,e]
    exact of_decide_eq_true (List.all_eq_true.mp (compact_catalogue _ _) p m)
  obtain ⟨t,n,l,a,z,u⟩ := spec.resolve_left k
  rw [valid,t] at v
  have s := (scan_exact v).trans h.known.size
  have good : d.op.OK := h.known.batch.valid
  have g : d.group.length = d.op.width-d.op.rule.killed+d.op.added :=
    (good.slots d.base d.owner).1
  have r : d.op.added ≤ d.op.rule.padLong.toNat := by
    unfold Action.added Recipe.added
    cases d.op.rule.padLong <;> cases d.op.long <;> decide
  have j := h.known.uncut h.main (by omega)
  exact ⟨by omega,x,j,by omega,by omega,by omega,by omega,h.known.gross,u⟩

theorem Compact.closing (c : d.Compact) (h : d.Core) :
    (d.mark d.z).rank = d.base+d.op.width ∧ (d.mark d.z).dummy = false :=
  let e := h.known.fragment.finish (by rw [Nat.zero_add,c.full])
  ⟨e.1,e.2.1⟩

end Job
end
end CubicHP.Ratio.Frontier.Interval.Edit
