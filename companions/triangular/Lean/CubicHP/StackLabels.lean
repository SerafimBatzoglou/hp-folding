module

public import CubicHP.StackCode

/-! Translate the syntactic continuations into a finite label type for TM2. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open Turing
open scoped Classical
noncomputable section

abbrev Path := List Code

def after (k : Port) (again : Option Bool → Bool) (body : Option Bool → Code)
    (a : Option Bool) (r : Path) : Path :=
  if again a then Code.read k again body :: r else r

/-- Only syntactic continuations, including each loop back edge. -/
def labels : Code → Path → Finset Path
  | .skip, r => {[Code.skip] ++ r}
  | .put k b, r => {Code.put k b :: r}
  | .seq p q, r => insert ((p ;;ₛ q)::r) (labels p (q::r) ∪ labels q r)
  | .read k again body, r =>
    insert (.read k again body :: r)
      (Finset.univ.biUnion fun a => labels (body a) (after k again body a r))

theorem first (p : Code) (r : Path) : p :: r ∈ labels p r := by
  cases p <;> simp [labels]

abbrev Label (L : Finset Path) := ↥(insert [] L : Finset Path)
variable (L : Finset Path)

def address (r : Path) : Label L :=
  if h : r ∈ insert [] L then ⟨r,h⟩ else ⟨[],by simp⟩

@[simp] theorem at_entry (p : Code) (r : Path) (h : labels p r ⊆ L) :
    (address L (p::r)).val = p::r := by
  have hh := h (first p r)
  simp [address,hh]

abbrev Gamma (_ : Port) := Bool
abbrev Stmt := TM2.Stmt Gamma (Label L) (Option Bool)
abbrev Cfg := TM2.Cfg Gamma (Label L) (Option Bool)

def jump (r : Path) : Stmt L := .load (fun _ => none) (.goto fun _ => address L r)

def code (l : Label L) : Stmt L :=
  match l.val with
  | [] => .halt
  | .skip :: r => jump L r
  | .put k b :: r => .push k (fun _ => b) (jump L r)
  | .seq p q :: r => jump L (p::q::r)
  | .read k again body :: r =>
    let go := fun a => jump L (body a :: after k again body a r)
    .pop k (fun _ a => a)
      (.branch Option.isSome
        (.branch (fun a => a.getD false) (go (some true)) (go (some false)))
        (go none))

def cfg (r : Path) (s : Store) : Cfg L := ⟨some (address L r),none,s⟩

theorem branch (k : Port) (again : Option Bool → Bool) (body : Option Bool → Code)
    (s : Store) (r : Path) (h : labels (.read k again body) r ⊆ L)
    {a : Option Bool} (hs : (s k).head? = a) :
    TM2.step (code L) (cfg L (.read k again body :: r) s) =
      some (cfg L (body a :: after k again body a r) (pop s k)) := by
  simp only [cfg,TM2.step,code,at_entry L _ _ h,TM2.stepAux,hs]
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

end

end CubicHP.Machine.Stack
