module

public import FccHP.CompareRound

/-! Deterministic mixed-radix numbering with an explicit inverse, including the dependent report alphabet. -/
@[expose] public section
namespace FccHP.Iterate
open Expander Mix Power Normalize Compare
variable {V X Y I J A : Type} {m n N t : ℕ}

structure Number (X : Type) where
  size : ℕ
  id : X ≃ Fin size

namespace Number

def fin (n : ℕ) : Number (Fin n) := ⟨n,Equiv.refl _⟩
def bool : Number Bool := ⟨2,finTwoEquiv.symm⟩
def bit : Number Table.Bit := ⟨2,(ZMod.finEquiv 2).toEquiv.symm⟩

def prod (x : Number X) (y : Number Y) : Number (X × Y) :=
  ⟨x.size*y.size,(x.id.prodCongr y.id).trans finProdFinEquiv⟩

def sum (x : Number X) (y : Number Y) : Number (X ⊕ Y) :=
  ⟨x.size+y.size,(x.id.sumCongr y.id).trans finSumFinEquiv⟩

def arr (x : Number X) (y : Number Y) : Number (X → Y) :=
  ⟨y.size^x.size,(x.id.arrowCongr y.id).trans finFunctionFinEquiv⟩

def sigma {f : Fin t → Type} (v : ∀ i, Number (f i)) : Number (Σ i, f i) :=
  ⟨∑ i, (v i).size,(Equiv.sigmaCongrRight (fun i => (v i).id)).trans finSigmaFinEquiv⟩

def report (i : Number I) (a : Number A) (t : ℕ) : Number (Report I A t) :=
  let dom := sigma (f := fun j : Fin t => Path I j.val) (fun j => (fin j.val).arr i)
  let q := dom.arr a
  ⟨q.size,(Equiv.piCurry (fun (j : Fin t) (_ : Path I j.val) => A)).symm.trans q.id⟩

theorem card [Fintype X] (x : Number X) : Fintype.card X = x.size :=
  (Fintype.card_congr x.id).trans (Fintype.card_fin _)

def menu (x : Number X) (d : X) : Menu X where
  seed := d
  order := (List.finRange x.size).map x.id.symm
  complete i := List.mem_map.mpr ⟨x.id i,List.mem_finRange _,x.id.symm_apply_apply _⟩

end Number

end FccHP.Iterate
