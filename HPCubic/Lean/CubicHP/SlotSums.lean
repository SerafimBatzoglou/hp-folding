module

public import CubicHP.TrackProgram

/-! Evaluate sums on the generated rows directly from traceback
records, without building a variable-length list of records on tape. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Finset Opt

def prefixWidth (ds : List Opt.Move) (j : ℕ) :=
  ∑ i ∈ range j, (record ds i).width

def issued (s : Stream) (ds : List Opt.Move) (j : ℕ) :=
  action (s.drop (prefixWidth ds j)) (record ds j)

def batch (s : Stream) (ds : List Opt.Move) (k i j : ℕ) :=
  (issued s ds j).slots (k + prefixWidth ds j) (i+j)

@[simp] theorem prefix_zero (ds : List Opt.Move) : prefixWidth ds 0 = 0 := by
  simp [prefixWidth]

theorem prefix_cons (d : Opt.Move) (ds : List Opt.Move) (j : ℕ) :
    prefixWidth (d::ds) (j+1) = d.width + prefixWidth ds j := by
  rw [prefixWidth,sum_range_succ',Nat.add_comm]
  rfl

theorem batch_cons (s : Stream) (d : Opt.Move) (ds : List Opt.Move) (k i j : ℕ) :
    batch s (d::ds) k i (j+1) = batch (s.drop d.width) ds (k+d.width) (i+1) j := by
  simp only [batch,issued,prefix_cons,List.drop_drop,Nat.add_assoc,record,List.getElem?_cons_succ]
  rw [Nat.add_comm 1 j]

theorem generate_sum (s : Stream) (ds : List Opt.Move) (k i : ℕ) (f : Slot → ℕ) :
    ((generate (issue s ds) k i).map f).sum =
      (∑ j ∈ range ds.length, ((batch s ds k i j).map f).sum) +
        f ⟨k+prefixWidth ds ds.length,i+ds.length,false,0⟩ := by
  induction ds generalizing s k i with
  | nil => simp [generate,issue]
  | cons d ds ih =>
    rw [issue,generate,List.map_append,List.sum_append,ih,List.length_cons,sum_range_succ']
    have e : batch s (d::ds) k i 0 = (action s d).slots k i := by
      simp [batch,issued,record]
    have q : i+(ds.length+1) = i+1+ds.length := by omega
    simp only [e,batch_cons,prefix_cons,q,show (action s d).width = d.width by rfl,
      ← Nat.add_assoc]
    omega

theorem action_sum (a : Action) (k i : ℕ) (f : Slot → ℕ) :
    ((a.slots k i).map f).sum =
      (∑ j ∈ range a.width, if j ∈ a.rule.deleted then 0
        else f ⟨k+j,i,false,a.credit j⟩) +
      if a.rule.padLong && a.long then f ⟨k+(a.width-1),i,true,0⟩ else 0 := by
  rw [Action.slots,List.map_append,List.sum_append,List.map_map,
    ← List.sum_toFinset _ a.distinct]
  have v : a.survivors.toFinset = (range a.width).filter fun j => j ∉ a.rule.deleted := by
    ext j
    simp [Action.mem_survivors]
  rw [v,sum_filter]
  simp only [Function.comp_def,ite_not]
  split <;> simp

set_option maxRecDepth 3000 in
theorem cap_recipe (n : ℕ) : recipe (min 162 n) = recipe n := by
  rcases le_total n 162 with l|l
  · rw [min_eq_right l]
  rw [min_eq_left l,show n = n-162+162 by omega]
  rfl

theorem cap_deleted (n j : ℕ) :
    min 5 j ∈ (recipe (min 162 n)).deleted ↔ j ∈ (recipe n).deleted := by
  have small : ∀ k : Fin 163, ∀ i ∈ (recipe k.val).deleted, i < 5 := by decide +kernel
  have v := small ⟨min 162 n,by omega⟩
  change ∀ i ∈ (recipe (min 162 n)).deleted, i < 5 at v
  rw [cap_recipe] at v ⊢
  rcases le_total j 5 with h|h
  · rw [min_eq_right h]
  exact ⟨fun e => by have := v _ e; omega,fun e => by have := v _ e; omega⟩

end CubicHP.Ratio.Frontier.Interval.Edit
