module

public import CubicHP.BendTime

/-! Compile global geometry given polynomial marker and local drawing
queries. The actual contacts are counted on the resulting linear word. -/
@[expose] public section
namespace CubicHP.Ratio
open Weave
noncomputable section

namespace Cost
open CubicHP.Machine.Stack

structure RailTime (r : Word → Rail) : Prop where
  mark : ∀ {U : Type} {x : U → Bits} {s : U → Word} {i : U → ℕ},
    Input x s → Num x i → Num x (fun u => (r (s u)).mark (i u))
  draw : ∀ {U : Type} {x : U → Bits} {s : U → Word} {i j : U → ℕ},
    Input x s → Num x i → Num x j → Location x (fun u => (r (s u)).draw (i u) (j u))

structure BeltTime (c : Word → Belt) : Prop where
  size : Num letters (fun w => (c w).n)
  high : Num letters (fun w => (c w).high)
  low : Num letters (fun w => (c w).low)
  front : RailTime (fun w => (c w).front)
  back : RailTime (fun w => (c w).back)

variable {U : Type} {x : U → Bits} {s : U → Word} {n i t : U → ℕ}
    {r : Word → Rail} {c : Word → Belt} {a : Word → ℕ}

theorem RailTime.span (h : RailTime r) (p : Input x s) (m : Num x n) :
    Num x (fun u => (r (s u)).span (n u)) :=
  h.mark p (m.sub (Num.lit _ 1))

theorem RailTime.seek (h : RailTime r) (p : Input x s) (m : Num x n) (k : Num x t) :
    Num x (fun u => (r (s u)).seek (n u) (t u)) := by
  apply (Num.tallyOf (m.sub (Num.lit _ 1)) (p := fun u j => (r (s u)).mark (j+1) ≤ t u)
    (fun {_} g {_ _} src j => (h.mark (p.via g src) j.succ).cmp (k.via g src))).congr
  exact fun _ => (Rail.seek_count ..).symm

theorem RailTime.piece (h : RailTime r) (b : Bool) (p : Input x s) (m : Num x n)
    (q : Num x i) (k : Num x t) :
    Location x (fun u => (r (s u)).piece (n u) b (i u) (t u)) := by
  have step : Num x (fun u => (r (s u)).gap (i u)) := (h.mark p q.succ).sub (h.mark p q)
  have z := (Num.lt q.succ m).loc
    ((q.eq m.top).loc (m.turn b step k) (h.draw p q k)) (m.center b q)
  apply z.congr
  intro u
  unfold Rail.piece
  split_ifs <;> rfl

theorem RailTime.path (h : RailTime r) (b : Bool) (p : Input x s) (m : Num x n)
    (k : Num x t) :
    Location x (fun u => (r (s u)).path (n u) b (t u)) := by
  have q := h.seek p m k
  exact h.piece b p m q (k.sub (h.mark p q))

theorem BeltTime.path (h : BeltTime c) : Plots (fun w => (c w).path) := by
  intro V y w j p k
  have m := h.size.via w p
  have hi := h.high.via w p
  have lo := h.low.via w p
  have a := h.front.span p m
  have d : Num y (fun v => (c (w v)).d) := a.add hi
  have e : Num y (fun v => (c (w v)).e) := d.add (h.back.span p m)
  exact (k.cmp a).loc (h.front.path false p m k)
    ((k.lt d).loc (hi.link 1 (k.sub a))
      ((k.cmp e).loc (h.back.path true p m (e.sub k)) (lo.link 0 (k.sub e))))

theorem BeltTime.linear (h : BeltTime c) (f : Num letters a) :
    Plots (fun w i => (c w).path (tick w (a w) i)) := by
  intro V y w j p k
  have b : Num y (fun v => 2*Circle.period (w v) - a (w v) + j v) :=
    (((Num.lit _ 2).mul p.period).sub (f.via w p)).add k
  exact h.path p (b.mod p.period)

end Cost

open LocalPlan

/-- Supply schedules and local drawings, not a full solver or a
score-counting machine. All lookup functions have total extensions. -/
def MixedInputs : Prop :=
  ∃ (c : Word → Belt) (a : Word → ℕ), Cost.BeltTime c ∧ Cost.Num letters a ∧
    ∀ w, cutoff ≤ minority w →
      (c w).n = 8*groups w ∧ (c w).Paid w (a w) (front w) (back w)

theorem MixedInputs.compile (u : MixedInputs) : MixedDrawings := by
  obtain ⟨c,a,r,d,q⟩ := u
  obtain ⟨m,p,e⟩ := Cost.Plots.large
    (f := fun w i => (c w).path (tick w (a w) i)) (r.linear d) (fun w h => ⟨(q w h).2.fold,fun _ => rfl⟩)
  refine ⟨m,p,fun w h => ⟨c w,a w,(q w h).1,(q w h).2,?_⟩⟩
  have eq : (m w).pos = (q w h).2.fold.pos := funext fun i => (e w h i).symm
  have ext (f g : Fold w) (u : f.pos = g.pos) : f = g := by
    cases f
    cases g
    congr
  exact ext _ _ eq

theorem inputs_suffice (mixed : MixedInputs) (circular : CircularWalk) : Target :=
  drawings_suffice mixed.compile circular

end
end CubicHP.Ratio
