module

public import FccHP.PhaseCount

/-! Charge a discarded triple to just one flagged endpoint, even
when several of its six stream symbols have been marked. -/
@[expose] public section
namespace FccHP
open Seven
variable {g p bits : ℕ} {V : Type}
namespace Tripartite
variable {G : Tripartite V g} {i j l r u v : Inner g p}
  {x y a b e : Fin g} {t : Fin p}
  {c : Inner g p → Option (Side g p × Side g p)}

abbrev Occurrence (g p : ℕ) := Inner g p ⊕ Side g p
abbrev Endpoint (g p : ℕ) := Occurrence g p × Bool

def uses (c : Inner g p → Option (Side g p × Side g p)) (i : Inner g p)
    (a : Occurrence g p) :=
  a = .inl i ∨ ∃ l r, c i = some (l,r) ∧ (a = .inr l ∨ a = .inr r)

variable {B : Finset (Inner g p)} {W : Finset (Endpoint g p)}
  {D : Family bits p g} {pos : 0 < bits} {w : Word} {f : Fold w} {h : D.Layout pos w}

theorem user_unique (ok : D.Recovered pos h f B) (hi : i ∉ B) (hj : j ∉ B)
    {a : Occurrence g p} (u : uses (D.candidate pos f.coord) i a)
    (v : uses (D.candidate pos f.coord) j a) : i = j := by
  by_contra ne
  rcases u with rfl|⟨l,r,m,e⟩
  · rcases v with e|⟨_,_,_,e|e⟩
    · exact ne (Sum.inl.inj e)
    · contradiction
    · contradiction
  rcases v with rfl|⟨l',r',n,e'⟩
  · rcases e with e|e <;> contradiction
  obtain ⟨a,b,c,d⟩ := ok.2 i j hi hj ne _ _ _ _ m n
  rcases e with rfl|rfl <;> rcases e' with e'|e'
  · exact a (Sum.inr.inj e')
  · exact b (Sum.inr.inj e')
  · exact c (Sum.inr.inj e')
  · exact d (Sum.inr.inj e')

theorem charge (ok : D.Recovered pos h f B) (W : Finset (Endpoint g p)) :
    ∃ E : Finset (Inner g p), E.card ≤ B.card + W.card ∧
      ∀ i, i ∉ E → i ∉ B ∧ ∀ x : Endpoint g p,
        uses (D.candidate pos f.coord) i x.1 → x ∉ W := by
  classical
  let hit := fun i => ∃ x ∈ W, uses (D.candidate pos f.coord) i x.1
  let U := Finset.univ.filter (fun i => i ∉ B ∧ hit i)
  have size : U.card ≤ W.card := by
    let pick := fun i : ↥U => Classical.choose (Finset.mem_filter.mp i.property).2.2
    have props (i : ↥U) : pick i ∈ W ∧ uses (D.candidate pos f.coord) i.val (pick i).1 :=
      Classical.choose_spec (Finset.mem_filter.mp i.property).2.2
    rw [← Finset.card_attach]
    apply Finset.card_le_card_of_injOn pick (fun i _ => (props i).1)
    intro i _ j _ eq
    exact Subtype.ext (user_unique ok (Finset.mem_filter.mp i.property).2.1
      (Finset.mem_filter.mp j.property).2.1 (props i).2 (by rw [eq]; exact (props j).2))
  refine ⟨B ∪ U,(Finset.card_union_le _ _).trans (Nat.add_le_add_left size _),?_⟩
  intro i out
  obtain ⟨b,u⟩ := not_or.mp (mt Finset.mem_union.mpr out)
  exact ⟨b,fun x l m => u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,x,m,l⟩)⟩

end Tripartite
end FccHP
