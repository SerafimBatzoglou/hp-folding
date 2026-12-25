module

public import HP3D.SixPrepared

/-! Every integer level of the common rectangle has a row. Pair each row except the top with its immediate successor. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts Pads
noncomputable section
namespace Sweep

def bottom (f : Bool) (n : ℕ) : ℤ := if f then 0 else 1-(n:ℤ)
def top (f : Bool) (n : ℕ) : ℤ := if f then (n:ℤ)-1 else 0

variable {t : Sample} {B L P W w s : ℕ} {f : Bool} {b : Gaps} {F : FaceRows (Fin t.n) t}

theorem Setup.bounds (h : Setup F f B L P W w s b) (i : Fin t.n) :
    bottom f t.n ≤ F.level i ∧ F.level i ≤ top f t.n := by
  rw [h.slots.atLevel]
  cases f <;> simp [bottom,top,level,Prism.sign] <;> omega

theorem Setup.rect (h : Setup F f B L P W w s b) :
    F.Rectangle W (bottom f t.n) (top f t.n) := by
  refine ⟨fun a p q => ?_,fun i => by exact_mod_cast (h.widths i).1,h.start⟩
  have d : 0 ≤ Prism.sign f a ∧ Prism.sign f a < t.n := by
    cases f <;> simp [bottom,top,Prism.sign] at * <;> omega
  let i : Fin t.n := ⟨(Prism.sign f a).toNat,by omega⟩
  refine ⟨i,?_⟩
  rw [h.slots.atLevel]
  change Prism.sign f ((Prism.sign f a).toNat:ℤ)=a
  rw [Int.toNat_of_nonneg d.1]
  cases f <;> simp [Prism.sign]

theorem Setup.neighbors (h : Setup F f B L P W w s b) :
    ∃ (I : Finset (Fin t.n)) (next : Fin t.n → Fin t.n),
      I.card+1=t.n ∧ ∀ i ∈ I, F.level (next i)=F.level i+1 := by
  obtain ⟨u,e⟩ := h.rect.full (top f t.n) (by
    have := t.pos
    cases f <;> simp [top,bottom] <;> omega) le_rfl
  let I := univ.erase u
  have d (i : Fin t.n) : ∃ j, i ∈ I → F.level j=F.level i+1 := by
    by_cases a : i ∈ I
    · have y := h.bounds i
      have z := F.separate.ne (mem_erase.mp a).1
      obtain ⟨j,k⟩ := h.rect.full (F.level i+1) (by omega) (by omega)
      exact ⟨_,fun _ => k⟩
    exact ⟨i,fun v => (a v).elim⟩
  choose r k using d
  refine ⟨I,r,?_,k⟩
  rw [show I = univ.erase u from rfl,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have := t.pos
  omega

end Sweep
end

end Tiles

end HP3D.Profile.Runs
