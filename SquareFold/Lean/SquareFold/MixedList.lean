module

public import SquareFold.MixedMatch

/-! The load of a nested list is four per pair minus the number
of singleton partners. Only one rounding is needed for the whole list. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP Alignment
open Sites (Board)
variable {w : Word} {b : Board w} {L : List Pair}

def load (L : List Pair) : ℤ := 4*(L.length:ℤ) - L.countP Pair.single

theorem load_eq (L : List Pair) : load L = (L.map Pair.value).sum := by
  induction L with
  | nil => simp [load]
  | cons p L ih =>
    cases e : p.single <;> simp [load,Pair.value,e] at ih ⊢ <;> omega

theorem pay (good : ∀ m ∈ L, m.Valid b) (chain : L.Pairwise Pair.Before) :
    ∃ f : Fold w, load L ≤ 2*(paid f b.sites:ℤ)+1 := by
  let R := L.map Pair.offer
  have data : ∀ m ∈ R, Span b.n m ∧ Directed.Marks b m ∧
      1 < inner b.n m ∧ 1 < outer b.n m ∧ m.charge ≤ startPrice m := by
    intro m hm
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp hm
    have a := good p h
    exact ⟨a.ends.1,a.marks,a.ends.2.1,a.ends.2.2,(p.price.1.trans p.price.2).le⟩
  have follows : R.Pairwise (fun x y => Mixed.Entry b.n x y ∧ nested b.n x y) := by
    apply List.pairwise_map.mpr
    exact chain.imp_of_mem fun _ j h =>
      h.step (by have g := (good _ j).gap.1; split at g <;> omega)
  have draw : Mixed.Drawable b.n R :=
    ⟨fun _ i => (data _ i).1,fun _ i => (data _ i).2.2.2.2,(follows.imp fun h => h.1).isChain,
      (follows.imp fun h => h.2).isChain,fun _ i => lt_trans (by decide) (data _ i).2.2.1⟩
  obtain ⟨f,a⟩ := pay_list draw (fun _ i => (data _ i).2.1)
  have z : bill b.n R = tally R Match.charge := by
    cases e : R with
    | nil => simp [bill,tally]
    | cons x T =>
      rw [e] at data
      have u := (data x List.mem_cons_self).2.2.2.1
      have v := (data _ (List.getLast_mem (by simp))).2.2.1
      rw [bill,Drawing.Opening.loss,Drawing.Opening.loss]
      split_ifs <;> omega
  have val : tally R Match.charge = load L := by
    rw [load_eq,tally,List.map_map]
    exact congrArg List.sum (List.map_congr_left fun m _ => m.price.1)
  exact ⟨f,by omega⟩

theorem guarantee {W : ℤ} (good : ∀ m ∈ L, m.Valid b) (chain : L.Pairwise Pair.Before)
    (charge : 2*W ≤ load L) : ∃ f : Fold w, W ≤ (paid f b.sites:ℤ) := by
  obtain ⟨f,h⟩ := pay good chain
  exact ⟨f,by omega⟩

end SquareFold.Mixed
