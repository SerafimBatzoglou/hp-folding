module

public import CubicHP.StackCodeHeight

/-! Compute the packet count without ever raising two to a scale beyond the last used level. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Coding

open Computability NPComplete.CookLevin CubicHP.Code
variable {U R : Type} {k : U → R} {x : U → Tape} {r g i : U → ℕ}

theorem spans (r : ℕ) : Monotone (span r) :=
  monotone_nat_of_le_succ fun j => by
    rw [span]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem port_small (r i j : ℕ) (h : i < j) : ports r i ≤ span r j := by
  apply le_trans _ (spans r (show i+1 ≤ j from h))
  rw [span]
  exact Nat.le_mul_of_pos_right _ (span_pos _ _)

theorem capacity (b : Count k x g) (f : Count k x (fun u => 2^(2*r u))) :
    Count k x (fun u => 2^(2*r u) + 6*g u) :=
  f.add ((Count.const _ _ 6).mul b)

theorem portCount (a : Count k x r) (b : Count k x g) (c : Count k x i)
    (big : ∀ u, 4096 ≤ r u) (f : Count k x (fun u => 2^(2*r u)))
    (h : ∀ u, i u < height (r u) (g u)) :
    Count k x (fun u => ports (r u) (i u)) := by
  have z := scaleAt a b c (fun u => (h u).le)
  apply ((Count.const k x 2).mul z).pow2
  apply within (capacity b f).bound
  intro u
  have q := packets_max (big u) (g u)
  rw [packets_eq] at q
  exact (port_small _ _ _ (h u)).trans q

theorem spanCount (a : Count k x r) (b : Count k x g) (c : Count k x i)
    (big : ∀ u, 4096 ≤ r u) (f : Count k x (fun u => 2^(2*r u)))
    (h : ∀ u, i u ≤ height (r u) (g u)) :
    Count k x (fun u => span (r u) (i u)) := by
  let s := fun u j => unary (span (r u) (i u - j))
  have last : Fast k x (fun u => s u (i u)) :=
    (Fast.const k x (unary 1)).congr fun u => by simp only [s,Nat.sub_self,span]
  have bd : RangeBound k x i s := by
    apply (capacity b f).bound.range
    intro u j _
    have q := packets_max (big u) (g u)
    rw [packets_eq] at q
    exact (spans _ ((Nat.sub_le _ _).trans (h u))).trans q
  have step : Retreat k x i s := by
    let z := fun v : Earlier i =>
      pairBits (x v.1) (pairBits (unary v.2.val) (s v.1 (v.2.val+1)))
    let key := fun v : Earlier i => k v.1
    have p := Fast.refl key z
    have n : Count key z (fun v => i v.1) := p.first.trans (c.pull Sigma.fst)
    have j : Count key z (fun v => v.2.val) := p.second.first
    have w := portCount (r := fun v : Earlier i => r v.1) (g := fun v => g v.1)
      (p.first.trans (a.pull Sigma.fst)) (p.first.trans (b.pull Sigma.fst))
      (n.sub j.succ) (fun v => big v.1) (p.first.trans (f.pull Sigma.fst))
      (fun v => by have := h v.1; have := v.2.isLt; omega)
    have q : Count key z (fun v => span (r v.1) (i v.1 - (v.2.val+1))) := p.second.second
    apply (w.mul q).congr
    intro v
    exact (span.eq_2 ..).symm.trans
      (congrArg (span _) (by have := v.2.isLt; omega))
  exact Fast.reverseFold (s := s) c last bd step

theorem packetCount (a : Count k x r) (b : Count k x g)
    (big : ∀ u, 4096 ≤ r u) (f : Count k x (fun u => 2^(2*r u))) :
    Count k x (fun u => packets (r u) (g u)) :=
  (spanCount a b (heightCount a b) big f (fun _ => le_rfl)).congr fun _ => (packets_eq ..).symm

open Ratios Amplify
def radius (B : ℕ) (v : Factor) := Threshold.parameter (Q threshold) 36 (Coded.steps B v)

theorem large (B : ℕ) (v : Factor) : 4096 ≤ radius B v :=
  (Threshold.ready (Q threshold) 36 (Coded.steps B v)).big

theorem dimensions (B : ℕ) :
    Count Prod.fst (given Graphs.encode) (fun z => (Coded.plan B z).M) ∧
    Count Prod.fst (given Graphs.encode) (fun z => (Coded.plan B z).w) := by
  have t := Fast.refl Prod.fst (given Graphs.encode)
  have r : Count Prod.fst (given Graphs.encode) (fun z => radius B z.1) :=
    parameter_call (Q threshold) 36 B t.first
  have a : Graphs.Emits Prod.fst (given Graphs.encode) Prod.snd := t.second
  have f := ((Count.const _ _ 2).mul r).pow2
    (Count.of_key _ _ (fun v => 2^(2*radius B v)))
  exact ⟨packetCount r a.len (fun z => large B z.1) f,r.pow 4⟩

end CubicHP.Machine.Stack.Coding
