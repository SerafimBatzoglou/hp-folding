module

public import SquareFold.CutPaid
public import SquareFold.Subselection
public import SquareFold.JointPrice
public import SquareFold.MixedList
public import SquareFold.SwingList
public import SquareFold.SwingCircle
public import SquareFold.CloseTurn
public import SquareFold.CloseRows
public import SquareFold.CloseRing
public import SquareFold.MixedWinner

/-! Paid comparisons within the uniform crossing bound. -/
@[expose] public section

namespace SquareFold.Sites
open SquareHP SquareFold.Units

variable {s t S T : Finset ℤ} {n : ℤ} {P : ℤ → Prop}
  {w : Word} {c : ℕ} {A B : Finset (Idx w)}

theorem subset_witness_up (rev : Bool) (l : A ⊆ (arms w c).1) (r : B ⊆ (arms w c).2) :
    ∃ f : Slim w, ∀ m, runPrice rev A B (Slim.score c f) m :=
  Drawing.common_fold_up c _ _ _ (subset_placed rev l r)

end SquareFold.Sites

namespace SquareFold.Units
open SquareHP

variable {w : Word} {c : ℕ} {f g : Slim w} {A B : Finset (Idx w)}
  {rev m : Bool} {u v : ℤ}

theorem joint_witness_up (w : Word) (c : ℕ) : ∃ f : Slim w, Joint (arms w c).1 (arms w c).2 (Slim.score c f) := by
  obtain ⟨a,l⟩ := insertion_witness_up w c
  obtain ⟨b,r⟩ := Sites.subset_witness_up (w := w) (c := c) false
    (center_sub (arms w c).1) (Finset.Subset.refl _)
  exact ⟨Slim.select c a b,
    fun m => (l m).raise (by rw [Slim.select_score]; exact le_max_left _ _),
    fun m => (r m).raise (by rw [Slim.select_score]; exact le_max_right _ _)⟩

end SquareFold.Units

namespace SquareFold.Mixed
open SquareHP Alignment
open Sites (Board)
variable {w : Word} {b : Board w} {L : List Pair}

theorem pay_up (good : ∀ m ∈ L, m.Valid b) (chain : L.Pairwise Pair.Before) :
    ∃ f : Slim w, load L ≤ 2*(paid f b.sites:ℤ)+1 := by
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
  obtain ⟨f,a⟩ := pay_list_up draw (fun _ i => (data _ i).2.1)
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

theorem guarantee_up {W : ℤ} (good : ∀ m ∈ L, m.Valid b) (chain : L.Pairwise Pair.Before)
    (charge : 2*W ≤ load L) : ∃ f : Slim w, W ≤ (paid f b.sites:ℤ) := by
  obtain ⟨f,h⟩ := pay_up good chain
  exact ⟨f,by omega⟩

end SquareFold.Mixed

namespace SquareFold.Swing
open SquareHP Alignment
open Sites (Board)
variable {w : Word} {b : Board w} {L : List Matchup}

theorem pay_up (good : ∀ m ∈ L, m.Valid b) (chain : L.Pairwise Inside) :
    ∃ f : Slim w, 2*(L.length:ℤ) ≤ paid f b.sites := by
  let R := L.map Matchup.offer
  have data : ∀ m ∈ R, Shape b.n m ∧ SquareFold.Directed.Marks b m ∧
      1 < inner b.n m ∧ 1 < outer b.n m ∧ m.charge = 4 ∧ m.singleton = false := by
    intro m hm
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp hm
    have a := good p h
    exact ⟨a.shape,a.marks,a.clear.1,a.clear.2,by unfold Matchup.offer; split <;> rfl,
      by unfold Matchup.offer; split <;> rfl⟩
  have follows : R.Pairwise (fun x y => Entry b.n x y ∧ nested b.n x y) := by
    apply List.pairwise_map.mpr
    exact chain.imp_of_mem fun _ j h =>
      Matchup.follows h.1 h.2 (by have := (good _ j).gap.1; omega)
  have draw : Drawable b.n R := by
    refine ⟨fun _ i => (data _ i).1,?_,(follows.imp fun h => h.1).isChain,
      (follows.imp fun h => h.2).isChain,fun _ i => lt_trans (by decide) (data _ i).2.2.1⟩
    intro m i
    obtain ⟨_,_,_,_,p,s⟩ := data _ i
    simp [startPrice,p,s]
  obtain ⟨f,a⟩ := SquareFold.Directed.pay_list_up draw (fun _ i => (data _ i).2.1)
  have z : bill b.n R = 4*(R.length:ℤ) := by
    have all : R.map Match.charge = R.map (fun _ => (4:ℤ)) :=
      List.map_congr_left fun _ h => (data _ h).2.2.2.2.1
    have val : tally R Match.charge = 4*(R.length:ℤ) := by
      rw [tally,all,List.map_const',List.sum_replicate,nsmul_eq_mul,mul_comm]
    cases e : R with
    | nil => simp [bill]
    | cons x T =>
      rw [e] at data val
      have u := (data x List.mem_cons_self).2.2.2.1
      have v := (data _ (List.getLast_mem (by simp))).2.2.1
      rw [bill,val,Drawing.Opening.loss,Drawing.Opening.loss]
      split_ifs <;> omega
  have len : R.length = L.length := List.length_map _
  exact ⟨f,by omega⟩

variable {T A B C D : Finset ℤ} {i : Bool}

theorem together_up (t : Tight b.n T) (a : Group b T i A) (d : Group b T (!i) D)
    (u : Group b T (!i) B) (c : Group b T i C)
    (ab : Before A B) (cd : Before C D) (ad : Before A D) (bc : Before B C) :
    ∃ f : Slim w, 2*((min A.card D.card:ℕ)+(min B.card C.card:ℕ):ℤ) ≤ paid f b.sites := by
  have c' : Group b T (!(!i)) C := by simpa
  have z : (zipEnds i A D ++ zipEnds (!i) B C).Pairwise Inside := by
    refine List.pairwise_append.mpr ⟨ordered t a d,ordered t u c',?_⟩
    intro x p y q
    obtain ⟨_,l,r⟩ := mem p
    obtain ⟨_,v,w'⟩ := mem q
    exact ⟨(t _ (a.1 l) _ (u.1 v) (ab _ l _ v)).1,
      (t _ (c.1 w') _ (d.1 r) (cd _ w' _ r)).1⟩
  have h := pay_up (b := b) (fun m j => (List.mem_append.mp j).elim
    (valid t a d ad) (valid t u c' bc)) z
  simpa only [List.length_append,size,Nat.cast_add] using h

end SquareFold.Swing

namespace SquareFold.Swing
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {i : Bool} {n : ℤ} {T A B C D : Finset ℤ}

namespace Four
variable (h : Four b i T A B C D)
include h

theorem mixed_up :
    ∃ f : Slim w, 2*((min A.card D.card:ℕ)+(min B.card C.card:ℕ):ℤ) ≤ paid f b.sites :=
  together_up h.tight h.a h.d h.u h.c h.ab h.cd h.ad h.bc

theorem single_up :
    ∃ f : Slim w, 2*(min A.card (B.card+D.card):ℤ) ≤ paid f b.sites := by
  have group : Group b T (!i) (B ∪ D) := by
    refine ⟨Finset.union_subset h.u.1 h.d.1,fun x p => ?_⟩
    exact (Finset.mem_union.mp p).elim (h.u.2 x) (h.d.2 x)
  have sep : Before A (B ∪ D) :=
    fun x p y q => (Finset.mem_union.mp q).elim (h.ab x p y) (h.ad x p y)
  obtain ⟨f,k⟩ := pay_up (fun _ j => valid h.tight h.a group sep j) (ordered h.tight h.a group)
  rw [size,Finset.card_union_of_disjoint h.bd.disjoint] at k
  exact ⟨f,by omega⟩

end Four
end SquareFold.Swing

namespace SquareFold.Swing
open SquareHP Alignment Alignment.Match SquareFold.Directed
open Sites (Board)
variable {w : Word} {b : Board w} {n : ℤ}

namespace Matchup

variable {m p : Matchup}

end Matchup

variable {L : List Matchup}

theorem close_pay_up (good : ∀ m ∈ L, m.Close b) (chain : L.Pairwise Approach) :
    ∃ f : Slim w, 2*(L.length:ℤ) ≤ 1 + paid f b.sites := by
  let R := L.map Matchup.offer
  have data : ∀ m ∈ R, Shape b.n m ∧ SquareFold.Directed.Marks b m ∧
      0 < inner b.n m ∧ 1 < outer b.n m ∧ m.charge = 4 ∧ m.singleton = false := by
    intro m hm
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp hm
    have a := good p h
    exact ⟨a.shape,a.marks,a.clear.1,a.clear.2,by unfold Matchup.offer; split <;> rfl,
      by unfold Matchup.offer; split <;> rfl⟩
  have follows : R.Pairwise (fun x y => Entry b.n x y ∧ nested b.n x y) := by
    apply List.pairwise_map.mpr
    exact chain.imp_of_mem fun _ j h =>
      Matchup.step h.1 h.2.1 h.2.2 (by have := (good _ j).gap.1; omega)
  have draw : Drawable b.n R := by
    refine ⟨fun _ i => (data _ i).1,?_,(follows.imp fun h => h.1).isChain,
      (follows.imp fun h => h.2).isChain,fun _ i => (data _ i).2.2.1⟩
    intro m i
    obtain ⟨_,_,_,_,p,s⟩ := data _ i
    simp [startPrice,p,s]
  obtain ⟨f,a⟩ := SquareFold.Directed.pay_list_up draw (fun _ i => (data _ i).2.1)
  have z : 4*(R.length:ℤ) ≤ bill b.n R + 2 := by
    have all : R.map Match.charge = R.map (fun _ => (4:ℤ)) :=
      List.map_congr_left fun _ h => (data _ h).2.2.2.2.1
    have val : tally R Match.charge = 4*(R.length:ℤ) := by
      rw [tally,all,List.map_const',List.sum_replicate,nsmul_eq_mul,mul_comm]
    cases e : R with
    | nil => simp [bill]
    | cons x T =>
      rw [e] at data val
      have u := (data x List.mem_cons_self).2.2.2.1
      have v := (data _ (List.getLast_mem (by simp))).2.2.1
      rw [bill,val,Drawing.Opening.loss,Drawing.Opening.loss]
      split_ifs <;> omega
  have len : R.length = L.length := List.length_map _
  exact ⟨f,by omega⟩

end SquareFold.Swing

namespace SquareFold.Swing.Near
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {i : Bool} {n d : ℤ} {A B C D : Finset ℤ}

theorem ChainSize.paid_bound_up {k : ℕ} (h : ChainSize b k) :
    ∃ f : Slim w, 2*(k:ℤ) ≤ 1 + paid f b.sites := by
  obtain ⟨L,h,g,rfl⟩ := h
  exact close_pay_up h g

end SquareFold.Swing.Near

namespace SquareFold.Swing.Near
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {A B C D : Finset ℤ} {top : ℕ}

theorem witness_up (b : Board w) (top : ℕ) :
    ∃ f : Slim w, (paid f b.sites:ℤ) < 2*top+1 → Low b top := by
  by_cases ok : Low b top
  · exact ⟨Slim.blank w,fun _ => ok⟩
  unfold Low at ok
  obtain ⟨f,h⟩ := (not_not.mp ok).paid_bound_up
  exact ⟨f,fun _ => by omega⟩

end SquareFold.Swing.Near

namespace SquareFold.Mixed
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {L : List Pair}

theorem witness_up (b : Board w) :
    ∃ f : Slim w, ∀ W : ℤ, (paid f b.sites:ℤ) < W → Low b W := by
  obtain ⟨L,h⟩ := solve_some b
  obtain ⟨_,a,c⟩ := solve_legal h
  obtain ⟨f,k⟩ := pay_up a c
  refine ⟨f,fun W low R len good p => ?_⟩
  have := solve_max h len good p
  omega

end SquareFold.Mixed
