module

public import SquareFold.PriorSupport

/-! A required predecessor is nonempty and immediate. Filtering
empty columns preserves the predecessor, including at the seam. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

def Matching (g : Gains) (x y : Offer) :=
  Needs g y → x.centerLeft = y.centerLeft ∧ x.singleton = false

variable {g : Gains} {α : Type} {f : α → Option Offer} {L : List α}

theorem first_supported {p : α} (c : (p::L).IsChain (fun a b => Supports g (f a) (f b)))
    {y : Offer} (e : y ∈ (L.filterMap f).head?) (t : Needs g y) :
    ∃ x, f p = some x ∧ x.centerLeft = y.centerLeft ∧ x.singleton = false := by
  induction L generalizing p with
  | nil => contradiction
  | cons a L ih =>
    obtain ⟨b,g⟩ := List.isChain_cons_cons.mp c
    rw [List.filterMap_cons] at e
    cases q : f a with
    | none =>
      rw [q] at e
      obtain ⟨x,s,_⟩ := ih g e
      rw [q] at s
      contradiction
    | some z =>
      rw [q] at e
      have r : z = y := Option.some.inj (Option.mem_def.mp e)
      exact b _ (by rwa [← r]) t

theorem support_filter (c : L.IsChain (fun a b => Supports g (f a) (f b))) :
    (L.filterMap f).IsChain (Matching g) := by
  induction L with
  | nil => exact .nil
  | cons p L ih =>
    have s := ih c.tail
    rw [List.filterMap_cons]
    cases q : f p with
    | none => exact s
    | some z =>
      refine s.cons ?_
      intro y e t
      obtain ⟨x,g,r⟩ := first_supported c e t
      rwa [Option.some.inj (g.symm.trans q)] at r

theorem closed_support (c : Alignment.Closed (fun a b => Supports g (f a) (f b)) L) :
    onCircle (Matching g) (L.filterMap f) := by
  have h := support_filter c
  rw [List.filterMap_append] at h
  exact fun _ r => chain_rotation h r

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)
  (u : Bool) (k : ℕ)

theorem support_plan : onCircle (Matching (rule d h)) (plan d h u k) := by
  have a (v : Bool) := closed_map ((closed_windows _).rotate (column_projection d h k v))
  have b (v : Bool) := closed_map ((closed_progress _).rotate (column_projection d h k v))
  apply closed_support (f := emitAt d h u) (L := columnsAt d h k)
  apply List.isChain_iff_getElem.mpr
  intro j e
  exact linked_support _ _ _ _ (unique_reading d h false) (unique_reading d h true) u
    (List.isChain_iff_getElem.mp (a false) j e)
    (List.isChain_iff_getElem.mp (a true) j e)
    (List.isChain_iff_getElem.mp (b false) j e)
    (List.isChain_iff_getElem.mp (b true) j e)

theorem follows_circle (s : Sides A B) :
    onCircle (Follows (Sites.period w) (rule d h)) (plan d h u k) := by
  intro L r
  apply List.isChain_iff_getElem.mpr
  intro j e
  obtain ⟨a,b⟩ := List.isChain_iff_getElem.mp (free_circle s d h u k L r) j e
  have t := List.isChain_iff_getElem.mp (support_plan d h u k L r) j e
  exact ⟨a,b,fun i n => t ⟨i,n⟩⟩

theorem shift_witness (s : Sides A B) :
    ∃ f : Fold w, tally (plan d h u k) (net (rule d h)) ≤ 2*(2*(paid f (A ∪ B):ℤ)+1) := by
  obtain ⟨l,r⟩ := physical_turns s d h u k
  exact per_shift s (follows_circle d h u k s) l r

end SquareFold.Prior
