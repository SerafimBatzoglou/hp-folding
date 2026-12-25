module

public import CubicHP.LargeDecision

/-! Compiling the 228-site decision. The price is used only in
the analysis, so no procedure for a price table is needed here. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack Mixed

variable {U : Type} {x : U → Bits} {p : U → ℕ → Prop} {n m : U → ℕ}

theorem Query.sites (a : Query x p) (i : Num x m) (j : Num x n) :
    Num x (fun u => Suffix.sites (p u) (m u) (n u)) :=
  (j.tallyOf a).sub (i.tallyOf a)

theorem Query.targets (a : Query x p) (i : Num x m) (j : Num x n) :
    Num x (fun u => Suffix.targets (p u) (m u) (n u)) :=
  (j.sub i).sub (a.sites i j)

theorem Query.pieceSize (a : Query x p) (j : Num x n) :
    Num x (fun u => Double.size (p u) (n u)) :=
  a.sites (a.prev j) j

theorem Num.before (i : Num x n) : Num x (fun u => Double.before (n u)) :=
  (Num.lit _ 2).add (Num.mod ((Num.lit _ 5).sub (i.mod (Num.lit _ 4))) (Num.lit _ 4))

theorem Query.large (a : Query x p) (y : U → ℕ → ℕ) (j : Num x n) (b : Num x m) :
    Num x (fun u => (Double.large (p u) (y u) (n u) (m u)).code) := by
  have len := a.pieceSize j
  have mass := a.targets (j.sub len) j
  have c := Num.before (b.div (Num.lit _ 2))
  have h := (mass.sub c).sub (Num.lit _ 2)
  have pay := ((Num.lit _ 6).mul h).sub
    ((Num.lit _ 32).add ((Num.lit _ 3).mul (len.sub c)))
  exact ((Num.lit _ 2).mul c).add
    ((Num.eq pay (Num.lit _ 0)).cond (Num.lit _ 1) (Num.lit _ 0))

theorem Query.choose (a : Query x p) (y : U → ℕ → ℕ) {q : U → Policy}
    (small : Offer x (fun u => Policy.menu (q u))) :
    Offer x (fun u => Policy.menu (Double.choose (p u) (y u) (q u))) := by
  intro V g w n m src j b
  have word : Query w (fun v => p (g v)) := a.via g src
  have t := (Num.lit _ 228).cmp (word.pieceSize j)
  apply (t.cond (word.large (fun v => y (g v)) j b) (small g src j b)).congr
  intro v
  simp only [Policy.menu,Double.choose]
  split <;> rfl

end CubicHP.Ratio.Cost
