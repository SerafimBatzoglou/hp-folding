module

public import CubicHP.TrackOwners

/-! Polynomial-time computation of block boundaries, local clocks,
ordinary fillers and the assembled track, given local route queries. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open Slide CubicHP.Machine.Stack

structure BoardTime {U : Type} (x : U → Bits) (s : U → Board) : Prop where
  width : Num x (fun u => (s u).width)
  time : Access x (fun u => (s u).time)
  due : Access x (fun u => (s u).due)

def PlanTime {U : Type} (x : U → Bits) (F : U → Board.Plans) : Prop :=
  ∀ {a b i : U → ℕ}, Num x a → Num x b → Num x i →
    Location x (fun u => F u (a u) (b u) (i u))

variable {U V : Type} {x : U → Bits} {y : V → Bits} {s : U → Board}
    {a b i : U → ℕ} {cut : U → ℕ → Bool} {F : U → Board.Plans} {p : U → Site}

theorem Access.atNum {q : U → ℕ → ℕ} (r : Access x q) (m : Num x i) :
    Num x (fun u => q u (i u)) := r id (Writes.input _) m

theorem Num.diagonal (m : Num x i) : Location x (fun u => Board.diag (i u)) :=
  .xyz m.signed m.signed (.const _ 0)

theorem Location.move (h : Location x p) (m : Num x i) :
    Location x (fun u => Board.move (i u) (p u)) :=
  .xyz (m.signed.add h.first) (m.signed.add h.second) h.third

namespace BoardTime
variable (h : BoardTime x s)
include h

theorem via (g : V → U) (r : Writes y (fun v => x (g v))) :
    BoardTime y (fun v => s (g v)) :=
  ⟨h.width.via g r,fun {_} f {_ _} t i => h.time (g ∘ f) (Writes.via r f t) i,
    fun {_} f {_ _} t i => h.due (g ∘ f) (Writes.via r f t) i⟩

theorem part (l : Num x a) (r : Num x b) :
    BoardTime x (fun u => (s u).part (a u) (b u)) := by
  refine ⟨r.sub l,?_,?_⟩
  · intro W g z j src m
    exact (h.time g src ((l.via g src).add m)).sub (h.time g src (l.via g src))
  intro W g z j src m
  exact (h.due g src ((l.via g src).add m)).sub (h.due g src (l.via g src))

theorem charge : Num x (fun u => (s u).charge) := Access.atNum h.due h.width

theorem seam (c : Query x (fun u k => cut u k = true)) :
    Query x (fun u k => (s u).seam (cut u) k) := by
  intro W g z j src m
  exact (m.eq (Num.lit _ 0)).or ((m.eq (h.width.via g src)).or (c g src m))

theorem seek (c : Query x (fun u k => cut u k = true)) (t : Num x i) :
    Num x (fun u => (s u).seek (cut u) (i u)) := by
  apply Num.winner h.width.succ (f := fun u => (s u).before (cut u) (i u))
  intro W g z j src m
  have e := (h.seam c g src m).and ((h.time g src m).cmp (t.via g src))
  exact e.cond m.succ (Num.lit _ 0)

theorem nextAt (c : Query x (fun u k => cut u k = true)) (t : Num x i) :
    Num x (fun u => (s u).nextAt (cut u) (i u)) := by
  apply Num.winner h.width.succ (f := fun u => (s u).after (cut u) (i u))
  intro W g z j src m
  have e := (h.seam c g src m).and ((t.via g src).lt m)
  exact e.cond ((h.width.via g src).succ.sub m) (Num.lit _ 0)

theorem plot (c : Query x (fun u k => cut u k = true)) (q : PlanTime x F) (t : Num x i) :
    Location x (fun u => (s u).plot (cut u) (F u) (i u)) := by
  have l := h.seek c t
  have r := h.nextAt c l
  have k := h.time id (Writes.input _) l
  exact (k.eq t).loc l.diagonal ((q l r (t.sub k)).move l)

theorem plain (t : Num x i) : Location x (fun u => (s u).plain (i u)) := by
  apply h.plot (cut := fun _ => Board.every) (F := fun u => (s u).plainPlan) _ _ t
  · intro W g z j _ _
    exact Test.const z (true = true)
  intro a b j l r m
  exact Num.ladder ((h.time id (Writes.input _) r).sub (h.time id (Writes.input _) l)) m

theorem fill (q : PlanTime x F) : PlanTime x (fun u => (s u).fill (F u)) := by
  intro a b j l r m
  have e := h.part l r
  apply ((e.charge.eq (Num.lit _ 0)).loc (e.plain m) (q l r m)).congr
  intro u
  simp only [Board.fill,ite_apply]

end BoardTime
end CubicHP.Ratio.Cost
