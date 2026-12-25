module

public import CubicHP.Motion

/-! Exact signed coordinates at polynomial cost. Each coordinate is the
difference of two unary counts on the prefix of the direction list. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack

variable {U V : Type} {x y : U → Bits} {w : V → Bits} {a b : U → ℤ}
  {p : U → Path} {n : U → ℕ}

theorem ones (y : Bits) :
    (∑ i ∈ Finset.range y.length, if y[i]? = some true then 1 else 0) = y.count true := by
  induction y with
  | nil => simp
  | cons c y ih =>
    rw [List.length_cons, Finset.sum_range_succ',List.count_cons]
    simp only [List.getElem?_cons_succ,ih]
    cases c <;> simp

theorem Writes.ones (a : Writes x y) : Num x (fun u => (y u).count true) := by
  have h := a.len.sum (f := fun u i => if (y u)[i]? = some true then 1 else 0)
    (fun {_} g {_ _} src j => ((a.via g src).bit j true).cond (Num.lit _ 1) (Num.lit _ 0))
  exact h.congr fun _ => Cost.ones _

def Signed (x : U → Bits) (a : U → ℤ) :=
  ∃ m n, Num x m ∧ Num x n ∧ ∀ u, a u = (m u : ℤ) - n u

theorem Signed.via (h : Signed x a) (g : V → U) (s : Writes w (fun v => x (g v))) :
    Signed w (fun v => a (g v)) := by
  obtain ⟨_,_,i,j,e⟩ := h
  exact ⟨_,_,i.via g s,j.via g s,fun v => e (g v)⟩

theorem Signed.const (x : U → Bits) (c : ℤ) : Signed x (fun _ => c) :=
  ⟨_,_, Num.lit x c.toNat, Num.lit x (-c).toNat, fun _ => by dsimp; omega⟩

theorem Signed.add (h : Signed x a) (k : Signed x b) : Signed x (fun u => a u + b u) := by
  obtain ⟨_,_,i,j,e⟩ := h
  obtain ⟨_,_,l,m,d⟩ := k
  exact ⟨_,_,i.add l, j.add m, fun u => by simp only [e u,d u]; omega⟩

theorem Signed.sub (h : Signed x a) (k : Signed x b) : Signed x (fun u => a u - b u) := by
  obtain ⟨_,_,i,j,e⟩ := h
  obtain ⟨_,_,l,m,d⟩ := k
  exact ⟨_,_,i.add m, j.add l, fun u => by simp only [e u,d u]; omega⟩

theorem Signed.le (h : Signed x a) (k : Signed x b) : Test x (fun u => a u ≤ b u) := by
  obtain ⟨_,_,i,j,e⟩ := h
  obtain ⟨_,_,l,m,d⟩ := k
  exact (Num.cmp (i.add m) (l.add j)).iff fun u => by simp only [e u,d u]; omega

theorem Signed.eq (h : Signed x a) (k : Signed x b) : Test x (fun u => a u = b u) :=
  ((h.le k).and (k.le h)).iff fun _ => le_antisymm_iff.symm

def plus (f : Site → ℤ) (d : Site) := decide (f d = 1)
def minus (f : Site → ℤ) (d : Site) := decide (f d = -1)

theorem project (f : Site → ℤ) (zero : f 0 = 0) (add : ∀ a b, f (a+b) = f a + f b)
    (unit : ∀ d ∈ dirs, f d = -1 ∨ f d = 0 ∨ f d = 1)
    (p : Path) (ok : ∀ d ∈ p, d ∈ dirs) :
    f p.sum = ((p.map (plus f)).count true : ℤ) - (p.map (minus f)).count true := by
  induction p with
  | nil => simp [zero]
  | cons c p ih =>
    have a := ih fun d h => ok _ (List.mem_cons_of_mem _ h)
    rw [List.sum_cons,add,a,List.map_cons,List.map_cons,List.count_cons,List.count_cons]
    rcases unit c (ok _ (by simp)) with h|h|h <;> simp [plus,minus,h] <;> omega

theorem Motion.project (h : Motion x p) (ok : ∀ u, ∀ d ∈ p u, d ∈ dirs)
    (i : Num x n) (f : Site → ℤ) (zero : f 0 = 0) (add : ∀ a b, f (a+b) = f a + f b)
    (unit : ∀ d ∈ dirs, f d = -1 ∨ f d = 0 ∨ f d = 1) :
    Signed x (fun u => f ((p u).take (n u)).sum) := by
  refine ⟨_,_,((h.map (plus f)).take i).ones, ((h.map (minus f)).take i).ones, fun u => ?_⟩
  simp only [← List.map_take]
  exact Cost.project f zero add unit _ (fun d m => ok u d (List.mem_of_mem_take m))

structure Location (x : U → Bits) (l : U → Site) : Prop where
  first : Signed x (fun u => (l u).1)
  second : Signed x (fun u => (l u).2.1)
  third : Signed x (fun u => (l u).2.2)

theorem Motion.prefix (h : Motion x p) (ok : ∀ u, ∀ d ∈ p u, d ∈ dirs)
    (i : Num x n) : Location x (fun u => ((p u).take (n u)).sum) :=
  ⟨h.project ok i (·.1) rfl (fun _ _ => rfl) (by decide),
   h.project ok i (·.2.1) rfl (fun _ _ => rfl) (by decide),
   h.project ok i (·.2.2) rfl (fun _ _ => rfl) (by decide)⟩

theorem Motion.point (h : Motion x p) (ok : ∀ u, ∀ d ∈ p u, d ∈ dirs)
    (i : Num x n) : Location x (fun u => CubicHP.Ratio.point (p u) (n u)) :=
  h.prefix ok i.succ

theorem Motion.total (h : Motion x p) (ok : ∀ u, ∀ d ∈ p u, d ∈ dirs) :
    Location x (fun u => (p u).sum) := by
  simpa only [List.take_length] using h.prefix ok h.len

end CubicHP.Ratio.Cost
