module

public import CubicHP.Scan

/-! Polynomial-time assembly of the two prefix scans and their near
meeting given polynomial local decisions at a specified phase. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack Suffix
open scoped Classical

variable {U V : Type} {x : U → Bits} {w : V → Bits} {n m : U → ℕ}
  {p : U → ℕ → Prop} {o : U → Menu} {s t : U → ℕ → ℕ}

theorem Num.minimum (a : Num x n) (b : Num x m) :
    Num x (fun u => min (n u) (m u)) := by
  apply ((a.cmp b).cond a b).congr
  intro u
  split <;> omega

theorem Num.maximum (a : Num x n) (b : Num x m) :
    Num x (fun u => max (n u) (m u)) := by
  apply ((a.cmp b).cond b a).congr
  intro u
  split <;> omega

theorem Query.survives (a : Query x p) (i : Num x m) (b : Num x n) :
    Test x (fun u => Survives (p u) (m u) (n u)) := by
  have h := Num.all b.succ (p := fun u j =>
    m u < j → Suffix.weight (p u) (m u) ≤ Suffix.weight (p u) j) (by
      intro W g y j src l
      exact ((i.via g src).lt l).imp (((a.weight i).via g src).le
        (Query.weight (p := fun v => p (g v)) (a.via g src) l)))
  apply ((i.cmp b).and h).iff
  intro u
  simp only [Survives,Nat.lt_succ_iff]
  exact and_congr_right fun _ => forall_congr' fun _ => by tauto

theorem Num.net (b : Num x n) (c : Num x m) :
    Num x (fun u => Suffix.net (n u) (m u)) :=
  (b.minimum (Num.lit _ 227)).minimum
    ((Num.lit _ 1).maximum (c.div (Num.lit _ 2)))

def Offer (x : U → Bits) (o : U → Menu) : Prop :=
  ∀ {V : Type} (g : V → U) {y : V → Bits} {i j : V → ℕ},
    Writes y (fun v => x (g v)) → Num y i → Num y j →
    Num y (fun v => o (g v) (i v) (j v))

def Access (x : U → Bits) (s : U → ℕ → ℕ) : Prop :=
  ∀ {V : Type} (g : V → U) {y : V → Bits} {i : V → ℕ},
    Writes y (fun v => x (g v)) → Num y i → Num y (fun v => s (g v) (i v))

theorem Access.via (a : Access x s) (g : V → U) (src : Writes w (fun v => x (g v))) :
    Access w (fun v => s (g v)) :=
  fun {_} f {_ _} y j => a (g ∘ f) (Writes.via src f y) j

theorem Offer.via (a : Offer x o) (g : V → U) (src : Writes w (fun v => x (g v))) :
    Offer w (fun v => o (g v)) :=
  fun {_} f {_ _ _} y i j => a (g ∘ f) (Writes.via src f y) i j

theorem Offer.push (a : Offer x o) (q : Query x p) (i : Num x n) (b : Num x m) :
    Num x (fun u => Suffix.push (p u) (o u) (n u) (m u)) := by
  have code : Num x (fun u => o u (n u) (m u)) := a id (Writes.input _) i b
  have sites := (i.tallyOf q).sub ((q.prev i).tallyOf q)
  have z := Num.lit x 2
  exact (z.mul ((b.div z).add (Num.net sites code))).add (code.mod z)

theorem Offer.state (a : Offer x o) (q : Query x p) (h : Num x n) :
    Num x (fun u => Suffix.state (p u) (o u) (n u)) := by
  let val := fun u => visit (p u) (Suffix.push (p u) (o u)) 0 (n u)
  let tape := fun u j => unary (val u j)
  apply Fast.fold (a := tape) h
  · exact (Num.lit _ 0).congr fun u => by simp [val,visit]
  · exact ((Num.lit _ 455).mul h).bound.range fun u j e =>
      (bounded (p u) (o u) (n u) j).trans (Nat.mul_le_mul_left _ e)
  · have src := Advance.source (fun _ => ()) x n tape
    have idx := Advance.index (fun _ => ()) x n tape
    have cur : Num _ (fun v : Visit n => val v.1 v.2.val) :=
      Advance.state (fun _ => ()) x n tape
    have ok := Query.survives (p := fun v : Visit n => p v.1)
      (q.via Sigma.fst src) idx.succ (h.via Sigma.fst src)
    have next := Offer.push (o := fun v : Visit n => o v.1) (p := fun v => p v.1)
      (a.via Sigma.fst src) (q.via Sigma.fst src) idx.succ cur
    apply Count.congr (ok.cond next cur)
    intro v
    exact (visit.eq_2 _ _ _ _ _).symm

theorem Offer.markers (a : Offer x o) (q : Query x p) :
    Access x (fun u => Suffix.markers (p u) (o u)) := by
  intro W g y i src j
  exact (Offer.state (o := fun v => o (g v)) (p := fun v => p (g v))
    (a.via g src) (q.via g src) j).div (Num.lit _ 2)

theorem Num.meeting (h : Num x n) (l : Access x s) (r : Access x t) :
    Num x (fun u => Meeting.choose (s u) (t u) (n u)) := by
  have i : Num x (fun u => Meeting.first (s u) (t u) (n u)) := by
    apply Num.locate h.succ (Num.lit _ 0)
      (p := fun u => Meeting.crossed (s u) (t u) (n u))
    intro W g y j src a
    exact (r g src ((h.via g src).sub a)).cmp (l g src a)
  have j := i.sub (Num.lit _ 1)
  have a := (r id (Writes.input _) (h.sub j)).sub (l id (Writes.input _) j)
  have b := (l id (Writes.input _) i).sub (r id (Writes.input _) (h.sub i))
  have early : Test x (fun u => Meeting.earlier (s u) (t u) (n u)
      (Meeting.first (s u) (t u) (n u))) := ((Num.lit _ 0).lt i).and (Num.lt a b)
  exact early.cond j i

end CubicHP.Ratio.Cost
