module

public import CubicHP.TrackDirectAtom

/-! Fixed patterns match the actual interval labels, starting at
the original rank determined by the optimizer prefix sum. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Opt
noncomputable section

theorem fixed_match {l h : Bool} {p : Pattern} {s : Stream}
    (m : p ∈ catalogue l h) (v : valid p s) (b : 8 < p.tag) :
    Match (masks p.tag) s := by
  rcases List.mem_append.mp m with x|x
  · simp only [special,List.mem_cons,List.not_mem_nil,or_false] at x
    rcases x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp x
  exact (scan_hit (masks z.1)).mp v

namespace Job
variable {d : Job} {r i : ℕ} (h : d.Known r)
include h

theorem Known.limit : d.base+d.op.width ≤ minority d.w-1 := by
  have v : d.base+d.op.width ≤ (row d.w d.o d.rev).length := h.batch.bound
  rwa [Interval.length] at v

theorem Known.size : d.atoms.length = d.op.width := by
  have e : d.base + d.op.width ≤ d.stock.length := h.batch.bound
  rw [atoms,List.length_take,List.length_drop]
  omega

theorem Known.matches (b : 8 < d.op.code) : Match (masks d.op.code) d.atoms := by
  obtain ⟨p,m,v,e⟩ := h.pattern
  rw [e] at b ⊢
  exact fixed_match m v b

omit h in
theorem atom_eq (d : Job) (l : i < d.op.width) :
    entry d.atoms i = entry d.stock (d.base+i) := by
  simp only [entry,atoms,List.getElem?_take_of_lt l,List.getElem?_drop]

theorem Known.plain (c : d.op.code = 120) :
    d.op.width = 1 ∧ Outgoing (entry d.stock d.base) := by
  have v := h.matches (by omega)
  rw [c,show masks 120 = [393664] by decide +kernel] at v
  have s : ∃ x, d.atoms = [x] ∧ Hit 393664 x := by
    generalize d.atoms = w at *
    cases v with
    | cons a b => cases b; exact ⟨_,rfl,a⟩
  obtain ⟨x,e,t⟩ := s
  have u := h.size
  rw [e] at u
  have f : d.op.width = 1 := u.symm
  have g := d.atom_eq (show 0 < d.op.width by omega)
  rw [e,Nat.add_zero] at g
  change x = entry d.stock d.base at g
  have k : x ≤ 18 := g.symm ▸ (row_small d.w d.o d.rev d.base)
  have a : ∀ j : Fin 19, Hit 393664 j.val → Outgoing j.val := by
    unfold Hit; decide
  rw [← g]
  exact ⟨f,a ⟨x,by omega⟩ t⟩

end Job
end
end CubicHP.Ratio.Frontier.Interval.Edit
