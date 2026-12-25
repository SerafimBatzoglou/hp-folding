module
public import Ratio.Prefix
public import Ratio.Individuals

/-! An outstanding prefix request can be paid by a graph path, closed
by the direct word check at the base, or referred to the child's list
of requests. A request carries the total price already incurred. -/
@[expose] public section
namespace Ratio.Band
open Pack Lanes

def Goal (w u : Flags) (t : ℕ) : Prop :=
  ShortPlan (u ++ w) ∨ ∃ s, mobile.Accept 0 (u ++ w) s ∧
    (t : ℤ) + Level.Bill w ≤ 3*(s : ℤ)

structure Tasks where
  head : Row
  data : Row

namespace Tasks
variable (A : Tasks)

def offset (x : ℕ) := field (A.head x) 0 16
def len (x : ℕ) := field (A.head x) 16 16
def item (x i : ℕ) := A.data (A.offset x + i)
def seq (x i : ℕ) := field (A.item x i) 8 68
def cost (x i : ℕ) := field (A.item x i) 0 8

def Holds (w : Flags) (x : ℕ) :=
  ∀ i, i < A.len x → ∀ u : Flags, Prefix.code u = A.seq x i → Goal w u (A.cost x i)

def ref (x i u t : ℕ) := decide (i < A.len x) && Nat.beq (A.seq x i) u &&
    Nat.beq (A.cost x i) t

theorem ref_ok {w : Flags} {x i t : ℕ} {u : Flags}
    (h : A.Holds w x) (p : A.ref x i (Prefix.code u) t) : Goal w u t := by
  simp only [ref,Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq] at p
  rw [← p.2]
  exact h i p.1.1 u p.1.2.symm

end Tasks

structure Paths where
  rows : Row
  count : ℕ

def Paths.Ok (p : Paths) := ∀ i, i < p.count → Prefix.Sound (p.rows i)

def pay (X : Level) (x u t z : ℕ) :=
  let a := get (X.read (Prefix.stop z)) x
  Nat.beq (Prefix.word z) u && decide (0 < a) && decide (t+115 ≤ 3 * Prefix.score z + a)

theorem pay_ok {X : Level} {x z t : ℕ} {w u : Flags} (r : X.Real w x)
    (p : Prefix.Sound z) (m : pay X x (Prefix.code u) t z) : Goal w u t := by
  obtain ⟨v,label,path⟩ := p
  simp only [pay,Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq] at m
  have eq := Prefix.inj (label.trans m.1.1)
  subst v
  have val : X.value x (Prefix.stop z) = some
      ((get (X.read (Prefix.stop z)) x : ℤ)-115) := by
    rw [Level.value,ite_eq_right (by omega)]
  obtain ⟨s,suffix,credit⟩ := r.2.2 _ _ val
  exact Or.inr ⟨_,path.finish suffix,by omega⟩

structure Stage where
  level : Level
  tasks : Tasks
  fresh : Bool

def Stage.Good (S : Stage) (w : Flags) (x : ℕ) :=
  S.level.Real w x ∧ S.tasks.Holds w x ∧ (S.fresh = true ↔ w = [])

def resolve (p : Paths) (S : Stage) (x u t a : ℕ) : Bool :=
  let j := a >>> 2
  if field a 0 2 = 0 then decide (j < p.count) && pay S.level x u t (p.rows j)
  else if field a 0 2 = 1 then S.fresh && decide (j < 41754) &&
    Nat.beq (Prefix.code (individual j)) u
  else S.tasks.ref x j u t

theorem resolve_ok {p : Paths} {S : Stage} {x t a : ℕ} {w u : Flags}
    (ok : p.Ok) (g : S.Good w x) (m : resolve p S x (Prefix.code u) t a) :
    Goal w u t := by
  simp only [resolve] at m
  split at m
  · obtain ⟨b,h⟩ := Bool.and_eq_true_iff.mp m
    exact pay_ok g.1 (ok _ (of_decide_eq_true b)) h
  split at m
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq] at m
    rw [g.2.2.mp m.1.1,Goal,List.append_nil,← Prefix.inj m.2]
    exact Or.inl (case_plan _ m.1.2)
  · exact S.tasks.ref_ok g.2.1 m

end Ratio.Band
