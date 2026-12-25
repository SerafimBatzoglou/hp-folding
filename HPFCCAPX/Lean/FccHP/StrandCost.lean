module

public import FccHP.StrandCaps

/-! A legal strand in any guarded location pays only for its
two boundary tips. In particular it has no piece seeds at all. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}
variable {xs ys zs : List (Tag q)}

theorem Enclosed.away_caps (h : Enclosed w o (L.strand (xs++a::ys)))
    (legal : L.Legal (xs++a::ys)) (g : VisitAt w L (o+(L.strand xs).length) a)
    (left : g.mid ∉ caps w k M o)
    (right : g.mid ∉ caps w k M (o+(L.strand (xs++a::ys)).length-1)) :
    L.Programmed g.mid := by
  rcases xs.eq_nil_or_concat' with rfl|⟨zs,b,rfl⟩
  · exact (left (by simpa using g.begin_cap)).elim
  cases ys with
  | nil =>
    apply False.elim
    apply right
    have e : o+(L.strand (zs++[b]++a::[])).length =
        o+(L.strand (zs++[b])).length+(L.visit a).length := by simp [Nat.add_assoc]
    rw [e]
    exact g.end_cap
  | cons c ys =>
    exact Enclosed.internal (xs := zs) (b := b) (c := c) (ys := ys)
      (by simpa using h) (by simpa using legal) g

theorem Alphabet.Legal.cost (legal : L.Legal xs) : WordCost L (L.strand xs) 2 := by
  refine ⟨L.strand_ends _,?_,?_⟩
  · intro w o h i lo hi
    obtain ⟨ys,a,zs,rfl,l,u⟩ := h.find_visit lo hi
    exact (h.at_split.inspect l u).1
  · intro w o h
    let E := caps w k M o
    let F := caps w k M (o+(L.strand xs).length-1)
    refine ⟨E ∪ F,(Finset.card_union_le E F).trans (Nat.add_le_add
      (caps_card w k M o) (caps_card w k M _)),?_⟩
    intro i lo hi mid out
    obtain ⟨ys,a,zs,rfl,l,u⟩ := h.find_visit lo hi
    have eq := (h.at_split.inspect l u).2.mp mid
    subst i
    exact h.away_caps legal h.at_split (fun m => out (Finset.mem_union_left _ m))
      (fun m => out (Finset.mem_union_right _ m))

theorem Alphabet.Legal.seeds (legal : L.Legal xs) :
    pieceSeeds (L.strand xs) k M = ∅ ∧ (programSeeds (L.strand xs) L).card ≤ 2 :=
  legal.cost.seeds

end FccHP
