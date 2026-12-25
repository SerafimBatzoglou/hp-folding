module

public import CubicHP.SmallDecision
public import CubicHP.RowTime

/-! Compile the actual small decision. Lookup is over a fixed finite
type even on queries outside the intended piece domain. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack LocalPlan

variable {U : Type} {x : U → Bits} {p : U → ℕ → Prop} {t : U → ℕ → ℕ}
  {i n b u : U → ℕ}

theorem Num.reserve (l : Num x i) (r : Num x n) (a : Num x u) :
    Num x (fun v => LocalPlan.reserve (i v) (n v) (u v)) :=
  (Num.lt l.succ r).cond (a.mod (Num.lit _ 2)) (Num.lit _ 0)

theorem Num.phase (a : Num x u) (h : Num x b) :
    Reads x (fun v => LocalPlan.phase (u v) (b v)) :=
  Num.residue ((a.div (Num.lit _ 2)).sub h) 3

theorem Query.key (a : Query x p) (read : Access x t) (h : Num x n) (j : Num x u) :
    Reads x (fun v => LocalPlan.key (p v) (t v) (n v) (u v)) := by
  have l := a.prev h
  have z := Num.reserve l h j
  exact (a.row read l h z).pair (j.phase z)

theorem Query.decision (a : Query x p) (read : Access x t) (y : U → ℕ → ℕ)
    (h : Num x n) (j : Num x u) :
    Num x (fun v => (decidePiece (p v) (t v) (y v) (n v) (u v)).code) := by
  have f := a.key read h j
  have markers := f.number (fun k => emitted (select k))
  have pay := f.number (fun k => value k.1 0 (select k))
  have prev := Num.reserve (a.prev h) h j
  exact ((Num.lit _ 2).mul (markers.sub prev)).add
    ((pay.eq (Num.lit _ 0)).cond (Num.lit _ 1) (Num.lit _ 0))

theorem Query.small (a : Query x p) (read : Access x t) (y : U → ℕ → ℕ) :
    Offer x (fun v => Mixed.Policy.menu (decidePiece (p v) (t v) (y v))) := by
  intro V g w n u src h j
  exact Query.decision (p := fun v => p (g v)) (t := fun v => t (g v))
    (a.via g src) (read.via g src) (fun v => y (g v)) h j

end CubicHP.Ratio.Cost
