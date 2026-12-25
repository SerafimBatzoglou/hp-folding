module

public import FccHP.WriteStrand

/-! At most one center can use a given P tip, even across distinct
charts or purported descriptions of the alternating piece. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}
variable {xs ys zs : List (Tag q)}

open scoped Classical in
noncomputable def caps (w : Word) (k M p : ℕ) :=
  Finset.univ.filter fun i : Idx w =>
    Center i ∧ ∃ b : Piece w k M, b.start.val = p ∧ b.finish ∈ bonded i

theorem cap_mem : i ∈ caps w k M o ↔
    Center i ∧ ∃ b : Piece w k M, b.start.val = o ∧ b.finish ∈ bonded i := by
  classical
  simp only [caps,Finset.mem_filter,Finset.mem_univ,true_and]

theorem caps_card (w : Word) (k M p : ℕ) : (caps w k M p).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i h j g
  obtain ⟨u,b,bi,link⟩ := cap_mem.mp h
  obtain ⟨v,c,cj,other⟩ := cap_mem.mp g
  have same : b.start = c.start := Fin.ext (bi.trans cj.symm)
  have eq := b.unique b.start_mem (by rw [same]; exact c.start_mem)
  subst c
  exact bonded_unique u v link other b.stop

theorem VisitAt.begin_cap (h : VisitAt w L o a) : h.mid ∈ caps w k M o := by
  obtain ⟨b,_,leg,_,e,_⟩ := h.legs
  exact cap_mem.mpr ⟨h.center,b,e,leg.attached⟩

theorem VisitAt.end_cap (h : VisitAt w L o a) :
    h.mid ∈ caps w k M (o+(L.visit a).length-1) := by
  obtain ⟨_,b,_,leg,_,e⟩ := h.legs
  exact cap_mem.mpr ⟨h.center,b,by omega,leg.attached⟩

theorem Enclosed.internal {b c : Tag q}
    (h : Enclosed w o (L.strand (xs++b::a::c::ys)))
    (legal : L.Legal (xs++b::a::c::ys))
    (g : VisitAt w L (o+(L.strand (xs++[b])).length) a) :
    L.Programmed g.mid := by
  have prev := h.at_split
  have next : VisitAt w L (o+(L.strand (xs++[b,a])).length) c := by
    apply Enclosed.at_split (ys := ys)
    simpa using h
  obtain ⟨one,rest⟩ := List.isChain_cons_cons.mp (List.isChain_append.mp legal).2.1
  have two := (List.isChain_cons_cons.mp rest).1
  apply g.programmed prev next _ _ one two
  · simp [Nat.add_assoc]
  · simp [Nat.add_assoc]

end FccHP
