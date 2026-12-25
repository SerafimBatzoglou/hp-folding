module

public import CubicHP.TenQuerySound

/-! Explicit indexing of assignments, random tapes and table cells. -/
@[expose] public section
namespace CubicHP.Amplify

structure Numbering (X : Type) where
  n : ℕ
  idx : X ≃ Fin n

namespace Numbering

variable {X Y : Type}

def fin (k : ℕ) : Numbering (Fin k) := ⟨k,Equiv.refl _⟩
def bit : Numbering LongCode.Bit := ⟨2,(ZMod.finEquiv 2).toEquiv.symm⟩
def pair (x : Numbering X) (y : Numbering Y) : Numbering (X × Y) :=
  ⟨x.n*y.n,(Equiv.prodCongr x.idx y.idx).trans finProdFinEquiv⟩
def either (x : Numbering X) (y : Numbering Y) : Numbering (X ⊕ Y) :=
  ⟨x.n+y.n,(Equiv.sumCongr x.idx y.idx).trans finSumFinEquiv⟩
def fn (x : Numbering X) (y : Numbering Y) : Numbering (X → Y) :=
  ⟨y.n^x.n,(Equiv.arrowCongr x.idx y.idx).trans finFunctionFinEquiv⟩
def words (x : Numbering X) := fn x bit
def order [Inhabited X] (x : Numbering X) : LongCode.Order X :=
  ⟨default,List.ofFn x.idx.symm,fun i => List.mem_ofFn.mpr (x.idx.symm.surjective i)⟩

theorem size [Fintype X] (x : Numbering X) : Fintype.card X = x.n :=
  (Fintype.card_congr x.idx).trans (Fintype.card_fin _)

theorem positive [Nonempty X] (x : Numbering X) : 0 < x.n := by
  obtain ⟨a⟩ := ‹Nonempty X›
  exact (x.idx a).pos

theorem avg [Fintype X] (x : Numbering X) (f : Fin x.n → ℚ) :
    Mix.mean f = Mix.mean (fun i => f (x.idx i)) := by
  simp only [Mix.mean,x.idx.sum_comp,x.size,Fintype.card_fin]

end Numbering

end CubicHP.Amplify
