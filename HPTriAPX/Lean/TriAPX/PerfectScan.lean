module
public import TriAPX.MirrorText

/-! At the ceiling no marker can be missing. A marker with exactly
one compatible partner must yield a selected contact with that partner. -/
@[expose] public section
namespace TriAPX
open Finset

theorem Triples.perfect {α : Type} [Fintype α] (B : Triples α) {f : Fold B.word}
    (even : Even (Fintype.card α)) (top : f.score = ceiling B.word) :
    markers B.word ⊆ f.scan.biUnion roots := by
  have h := (f.extract B.spelling.isolated B.spelling.odd).2.2.2
  rw [B.loss even,top] at h
  intro i m
  by_contra out
  have := card_pos.mpr (show (markers B.word \ f.scan.biUnion roots).Nonempty from
    ⟨i,mem_sdiff.mpr ⟨m,out⟩⟩)
  omega

theorem LocalPair.required {w : Word} (P : LocalPair w) {f : Fold w}
    (cap : Isolated w) (seen : P.u ∈ f.scan.biUnion roots)
    (only : ∀ a ∈ markers w, (block w P.u).card = (block w a).card → a = P.u ∨ a = P.v) :
    (P.pool f).Nonempty := by
  obtain ⟨e,h,g⟩ := mem_biUnion.mp seen
  obtain ⟨_,ne,sub,eq⟩ := f.scanned h
  have lt := f.scan_order cap h
  simp only [roots,mem_insert,mem_singleton] at g
  rcases g with u|u
  · have t := sub (show root w e.2 ∈ roots e by simp [roots])
    rcases only _ t (by rw [u,eq]) with v|v
    · exact (ne (u.symm.trans v.symm)).elim
    exact ⟨e,mem_filter.mpr ⟨h,u.symm,v⟩⟩
  have t := sub (show root w e.1 ∈ roots e by simp [roots])
  rcases only _ t (by rw [u,eq]) with v|v
  · exact (ne (v.trans u)).elim
  rw [v,←u] at lt
  exact (P.order.asymm lt).elim

namespace Slots.Outer
open Eight
variable {T : ℤ} (A : Outer 1 T)

/-- The unit guards used as a standalone word. -/
def standalone := A.item A.slideText.selfInsert

theorem exclusive (labels : Function.Injective A.rack.markSize) (j : Fin 4)
    (i : Idx A.slideText.word) (h : i ∈ markers A.slideText.word)
    (eq : (block A.slideText.word (A.standalone.pair j).u).card =
      (block A.slideText.word i).card) :
    i = (A.standalone.pair j).u ∨ i = (A.standalone.pair j).v := by
  let u := owner (visit false j false)
  let v := owner (visit false j true)
  change (block A.slideText.word (A.slideText.mark u)).card = _ at eq
  change i = A.slideText.mark u ∨ i = A.slideText.mark v
  obtain ⟨a,rfl,s⟩ := (A.slideText.matching h).mp eq
  have e := labels (show A.rack.markSize u.1 = A.rack.markSize a.1 from s)
  have p : u.1 = v.1 := (twin false j).1
  have t : u.2 = false ∧ v.2 = true := by
    change (owner (visit false j false)).2 = false ∧ (owner (visit false j true)).2 = true
    fin_cases j <;> decide +kernel
  cases q : a.2
  · exact .inl (congrArg _ (Prod.ext e.symm (q.trans t.1.symm)))
  exact .inr (congrArg _ (Prod.ext (e.symm.trans p) (q.trans t.2.symm)))

theorem perfect_links (labels : Function.Injective A.rack.markSize) {f : Fold A.slideText.word}
    (best : f.score = optimum A.slideText.word) : A.standalone.good f := by
  have top := best.trans (A.slide_optimal A rfl rfl).2
  have even : Even (Fintype.card (PairId 1)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact ⟨4,rfl⟩
  have seen := A.slideText.perfect even top
  intro j
  exact (A.standalone.pair j).required A.slideText.spelling.isolated
    (seen (A.standalone.pair j).left) (A.exclusive labels j)

end Slots.Outer
end TriAPX
