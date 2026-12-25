module

public import CubicHP.StackQuadJobs

/-! Reconstruct an individual input from its depth and base-four index by a polynomial fold. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Quad

open NPComplete.CookLevin
variable {A U R : Type} {k : U → R} {x : U → Tape}

variable {D : Jobs A} {a : U → A} {i j : U → ℕ}

theorem pathStep (D : Jobs A) (a : A) (i j t : ℕ) (h : t < i) :
    D.node a (i-t) (j/4^t) =
      D.child (D.node a (i-(t+1)) (j/4^(t+1))) (Jobs.slot (j/4^t)) := by
  rw [show i-t = i-(t+1)+1 by omega,Jobs.node,Nat.div_div_eq_div_mul,pow_succ]

theorem request (p : Programs D)
    (n : Count k x (fun u => D.level (a u)))
    (inp : Fast k x (fun u => D.input (a u)))
    (b : Count k x i) (c : Count k x j) (le : ∀ u, i u ≤ D.level (a u)) :
    Fast k x (fun u => D.input (D.node (a u) (i u) (j u))) := by
  let loc := fun u t => D.node (a u) (i u-t) (j u/4^t)
  let s := fun u t => D.input (loc u t)
  have start : Fast k x (fun u => s u (i u)) :=
    inp.congr fun u => by simp only [s,loc,Nat.sub_self,Jobs.node]
  have space : RangeBound k x i s := by
    intro r
    obtain ⟨P,e⟩ := inp.size r
    exact ⟨P,fun u key t _ => (D.fits _ _ _).trans (e u key)⟩
  have step : Retreat k x i s := by
    let arg := fun v : Earlier i => pairBits (x v.1) (pairBits (unary v.2.val) (s v.1 (v.2.val+1)))
    let key := fun v : Earlier i => k v.1
    let parent := fun v : Earlier i => loc v.1 (v.2.val+1)
    have q := Fast.refl key arg
    have t : Count key arg (fun v => v.2.val) := q.second.first
    have size : Count key arg (fun v => i v.1) := q.first.trans (b.pull Sigma.fst)
    have depth : Count key arg (fun v => D.level (a v.1)) := q.first.trans (n.pull Sigma.fst)
    have pos (v : Earlier i) : 0 < D.level (parent v) := by
      simp only [parent,loc,D.atDepth]
      have := le v.1
      have := v.2.isLt
      omega
    have lev : Count key arg (fun v => D.level (parent v)) :=
      (depth.sub (size.sub t.succ)).congr fun v => (D.atDepth ..).symm
    have rank : Count key arg (fun v => j v.1) := q.first.trans (c.pull Sigma.fst)
    have z := rank.quotPower (.const _ _ 4) t (fun _ => by decide)
    have pick : Selects key arg (fun v => Jobs.slot (j v.1/4^v.2.val)) :=
      Selects.of_count (Amplify.Numbering.fin 4) (z.modulo (.const _ _ 4) (fun _ => by decide))
    apply (pick (fun v digit => D.input (D.child (parent v) digit))
      (p.down parent pos lev q.second.second)).congr
    intro v
    exact congrArg D.input (pathStep D (a v.1) _ (j v.1) _ v.2.isLt).symm
  apply (Fast.reverseFold (s := s) b start space step).congr
  intro u
  simp [s,loc]

end CubicHP.Machine.Stack.Quad
