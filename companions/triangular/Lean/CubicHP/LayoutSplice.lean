module

public import CubicHP.LayoutEmit

/-! Flat composition for arbitrary spliced circuits and joined devices. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Clause Amplify

variable {X Y : Type} {n : ℕ}

theorem spliced (c : Circuit n) (k : Expr.Cont n) (rest : Block)
    (h : Follows k (lower c) rest) :
    lower (splice c k) = front (lower c).rows rest := by
  induction c with
  | out i =>
    rw [splice,lower,front_nil]
    exact h id _ rfl (fun _ => rfl) rfl
  | @gate m g r ih =>
    rw [splice,lower,lower,ih,front_add]
    · rfl
    intro t α i eq hu eu
    apply h
    · simp only [lower,front,List.singleton_append,List.length_cons]
      omega
    · intro j
      exact (hu j.succ).trans (old j)
    · exact eu

def Makes (p : Device X) (d : Gen X) :=
  ∀ {m} (ρ : X → Fin m), lower (p.build ρ) = d m (slot ∘ ρ)

theorem Makes.last (e : Expr X) : Makes (Device.last e) (expr e) := by
  intro m ρ
  let b := expr e m (slot ∘ ρ)
  have h := emit e ρ (fun _ i => .out i) ⟨[],b.out⟩ (by
    intro t α i _ _ v
    rw [lower,v])
  simp only [front,List.append_nil] at h
  exact h

def operation (op : Bool → Bool → Bool) (a b : Bit) := flag (op (decide (a=1)) (decide (b=1)))

theorem Makes.join {p q : Device X} {a b : Gen X} (op : Bool → Bool → Bool)
    (ha : Makes p a) (hb : Makes q b) :
    Makes (Device.join op p q) (combine (operation op) a b) := by
  intro n ρ
  let l := a n (slot ∘ ρ)
  let r := b (n+l.rows.length) (slot ∘ ρ)
  let g : Row := ⟨l.out,r.out,operation op⟩
  let s : Block := ⟨[g],n+l.rows.length+r.rows.length⟩
  change lower (splice (p.build ρ) _) = front (l.rows ++ r.rows) s
  rw [← front_add,show l.rows = _ from congrArg Block.rows (ha ρ).symm]
  apply spliced
  intro m α u eq hu eu
  rw [ha] at eq eu
  change m = n+l.rows.length at eq
  subst m
  have E : lower (q.build (α ∘ ρ)) = r := by rw [hb,hu.comp]
  rw [show r.rows = _ from congrArg Block.rows E.symm]
  apply spliced
  intro t β v eq' hv ev
  rw [E] at eq' ev
  simp only [lower,front,row,hv u,eu,ev,fresh,eq']
  rfl

theorem Makes.pull {p : Device Y} {a : Gen Y} (ha : Makes p a) (f : Y → X) :
    Makes (p.pull f) (fun n ρ => a n (ρ ∘ f)) :=
  fun ρ => ha (ρ ∘ f)

end CubicHP.Wires.Layout
