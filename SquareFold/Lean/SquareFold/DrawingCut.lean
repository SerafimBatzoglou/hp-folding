module

public import SquareFold.DrawingReading
public import SquareFold.ReplayBridge

/-! From placements to a common physical witness for the two
insertion bounds. Take a highest priced cut before drawing any
candidate. Other candidate families are separate obligations. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP SquareFold.Units

structure Placement {w : Word} (t : Finset (Idx w)) (marked : Bool) (charge : ℤ) where
  events : List Replay.Event
  feeds : List Replay.Feed
  mode : ℕ
  H : ℤ
  K : ℤ
  C : ℤ
  W : ℤ → Prop
  schedule : Replay.Schedule marked events feeds mode H
  layout : Layout t K feeds C W
  covers : charge ≤ H + K - Opening.loss C
  single : mode = 1 → K - Opening.loss C ≤ 0

variable {w : Word} {t : Finset (Idx w)} {marked : Bool} {charge : ℤ}

theorem Placement.fold (p : Placement t marked charge) :
    ∃ f : Fold w, charge ≤ 2*max 2 (paid f t:ℤ)+1 := by
  obtain ⟨f,h⟩ := p.layout.bound p.schedule p.single
  exact ⟨f,p.covers.trans h⟩

variable (c : ℕ) (rev : Bool) (a b : Finset (Idx w))

def bill (i : Bool × ℤ) :=
  Cuts.bill (armA rev a) (armB rev b) (tableBase rev a b i.1)
    (insertion rev a b (if i.1 then -1 else 2)) i.2

def Placed : Prop :=
  ∀ i ∈ (Finset.univ ×ˢ Cuts.cuts (armA rev a) (armB rev b)),
    5 < bill rev a b i → Nonempty (Placement (readSites rev (selected w c)) i.1 (bill rev a b i))

theorem common_fold (h : Placed c rev a b) :
    ∃ f : Fold w, ∀ k, runPrice rev a b (score c f) k := by
  let choices := Finset.univ (α := Bool) ×ˢ Cuts.cuts (armA rev a) (armB rev b)
  by_cases yes : choices.Nonempty
  · obtain ⟨i,hi,best⟩ := Finset.exists_max_image choices (bill rev a b) yes
    have top : ∃ f : Fold w, bill rev a b i ≤ 2*score c f+1 := by
      by_cases high : 5 < bill rev a b i
      · obtain ⟨p⟩ := h i hi high
        obtain ⟨f,q⟩ := p.fold
        exact ⟨restoreWalk rev f,by rwa [score,restore_paid]⟩
      exact ⟨line w,by unfold score; omega⟩
    obtain ⟨f,hf⟩ := top
    exact ⟨f,fun k j hj => (best (k,j) (Finset.mem_product.mpr
      ⟨Finset.mem_univ _,hj⟩)).trans hf⟩
  exact ⟨line w,fun k j hj => (yes ⟨(k,j),Finset.mem_product.mpr
    ⟨Finset.mem_univ _,hj⟩⟩).elim⟩

end SquareFold.Drawing
