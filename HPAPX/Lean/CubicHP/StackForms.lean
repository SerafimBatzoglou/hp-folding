module

public import CubicHP.StackAmplifiedFamily

/-! Read signed clauses from arbitrary ternary predicates and tabulate the corresponding ternary problems. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Forms

open Amplify Clause Constraint
variable {U R : Type} {k : U → R} {x : U → Tape}
    {l m : U → ℕ} {F : ∀ u, Formula (l u) (m u)}

def problem {n b : ℕ} (f : Formula n b) (pos : 0 < n) : Problem :=
  ⟨n,b,ternary f,pos⟩

structure Ready (k : U → R) (x : U → Tape) {l m : U → ℕ}
    (F : ∀ u, Formula (l u) (m u)) : Prop where
  pos : ∀ u, 0 < l u
  len : Count k x l
  vars : Count k x m
  get : ∀ (V : Type) (f : V → U) (z : V → Tape) (j : ∀ v, Fin (l (f v))),
    Fast (fun v => k (f v)) z (fun v => x (f v)) →
    Count (fun v => k (f v)) z (fun v => (j v).val) →
    (∀ d, Count (fun v => k (f v)) z (fun v => ((F (f v)).var (j v,d)).val)) ∧
      Selects (fun v => k (f v)) z (fun v d => (F (f v)).sign (j v,d))

theorem Ready.pull (h : Ready k x F) {V : Type} {f : V → U} {z : V → Tape}
    (src : Fast (fun v => k (f v)) z (fun v => x (f v))) :
    Ready (fun v => k (f v)) z (fun v => F (f v)) :=
  ⟨fun _ => h.pos _,Pins.count_from h.len src,Pins.count_from h.vars src,
    fun W g t j y i => h.get W (f ∘ g) t j (y.trans (src.pull g)) i⟩

theorem Ready.supply (h : Ready k x F) :
    Supplies k x (fun u => problem (F u) (h.pos u)) := by
  apply Fast.pair h.vars
  apply Table.ofFn h.len
  intro V f z j src idx
  obtain ⟨a,b⟩ := h.get V f z j src idx
  apply Fast.testBits (p := fun v => problem (F (f v)) (h.pos (f v))) (j := j) a
  intro y
  exact b.truth fun q => decide (∃ i, y i = q i)

theorem clauses {p : U → Problem} (h : Supplies k x p) :
    Ready k x (fun u => formula (p u).data) := by
  refine ⟨fun u => Nat.mul_pos (p u).pos (by decide),h.rows.mul (.const _ _ (Constraint.factor 3)),
    h.vars.add ((h.rows.mul (.const _ _ (2^3))).mul (.const _ _ 4)),?_⟩
  intro V f z i src idx
  obtain ⟨j,w,r⟩ := Literals.unpack (l := fun v => (p (f v)).rows) (d := 3) i idx
  have s : Supplies _ _ (fun v => p (f v)) := src.trans (Fast.pull h f)
  let a := fun v => (number.symm (i v)).1.1
  obtain ⟨b,c⟩ := s.access a j
  have t : Literals.Access (fun v => k (f v)) z (fun v => (p (f v)).data) a := ⟨b,c⟩
  exact ⟨t.literal s.vars j w r,t.signs w r⟩

end CubicHP.Machine.Stack.Forms
