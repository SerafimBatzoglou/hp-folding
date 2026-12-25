module

public import SquareFold.EntryPrice

/-! An insertion with price above one forces a nonempty
immediate predecessor. Removing empty columns preserves it. -/
@[expose] public section
namespace SquareFold.Alignment

def backs (x y : Option Offer) : Prop :=
  ∀ b, y = some b → b.insertion → 1 < b.charge →
    ∃ a, x = some a ∧ b.center = a.tip+1

variable {α : Type} {f : α → Option Offer} {L : List α}

theorem first_backed {p : α} (c : (p::L).IsChain (fun a b => backs (f a) (f b)))
    {y : Offer} (e : y ∈ (L.filterMap f).head?) (t : y.insertion) (v : 1 < y.charge) :
    ∃ x, f p = some x ∧ y.center = x.tip+1 := by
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
      exact b _ (by rwa [← r]) t v

theorem backed_filter (c : L.IsChain (fun a b => backs (f a) (f b))) :
    (L.filterMap f).IsChain Paired := by
  induction L with
  | nil => exact .nil
  | cons p L ih =>
    have s := ih c.tail
    rw [List.filterMap_cons]
    cases q : f p with
    | none => exact s
    | some z =>
      refine s.cons ?_
      intro y e t v
      obtain ⟨x,g,r⟩ := first_backed c e t v
      rwa [Option.some.inj (g.symm.trans q)] at r

theorem closed_paired (c : Closed (fun a b => backs (f a) (f b)) L) :
    onCircle Paired (L.filterMap f) := by
  have h := backed_filter c
  rw [List.filterMap_append] at h
  exact fun _ r => chain_rotation h r

end SquareFold.Alignment
