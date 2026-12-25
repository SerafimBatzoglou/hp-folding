module

public import CubicHP.FrontierBlock

/-! Compile the block plans once for all states. Check both possible
direct bits and all 36 pairs, including reversal of the switch bits. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Packed

def validate (d : Key) (g : Bag) (u v : Stream) (a : Plan) (t : ℕ) :=
  good d u v a.table && a.initial == 1 ||| supply a.table g &&
  good d [] v t && a.final == ask 1 0 ||| supply t g

theorem validate_ok {d : Key} {g : Bag} {u v : Stream} {a : Plan} {t : ℕ}
    (r : proper g) (h : validate d g u v a t) : Prepared d g u v a := by
  simp only [validate,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨r,h.1.1.1,h.1.1.2,t,h.1.2,h.2⟩

def before (w : Stream) := w.take (w.length-1)
def after (w : Stream) := w.drop (w.length-1)

structure Tape where
  key : Key
  rules : Bag
  lookup : Stream → Plan
  extra : Stream → ℕ

def Tape.book (a : Tape) := unpack a.key a.rules

def Tape.cert (a : Tape) (w : Stream) :=
  validate a.key a.rules (before w) (after w) (a.lookup w) (a.extra w)

def Tape.UsePlan (a : Tape) (w : Stream) :=
  Prepared a.key a.rules (before w) (after w) (a.lookup w)

def mid (s : ℕ) := s &&& 127
def plus (s : ℕ) := (s >>> 7) &&& 127
def minus (s : ℕ) := (s >>> 14) &&& 127

def Tape.run (a : Tape) (p q : Bag) (w : Stream) (s : ℕ) :=
  test (a.lookup w) p (wants q) (mid s) (plus s) (minus s)

def net (s : ℕ) : ℤ := (plus s:ℤ)-minus s

theorem Tape.correct {a : Tape} {p q : Bag} {w : Stream} {s : ℕ}
    (h : a.UsePlan w) (l : ready p) (r : ready q) (t : a.run p q w s) :
    Move a.book (unpack a.key p) w (unpack a.key q) (net s) := by
  have e : Move a.book (unpack a.key p) (before w ++ after w) (unpack a.key q) (net s) :=
    Prepared.move h l r t
  rwa [before,after,List.take_append_drop] at e

/-- The proof uses every finite pair, with no freestanding assumption
about the validity of the generated lookup indices. -/
def pairs : List Pair :=
  (List.finRange 6).flatMap fun i => (List.finRange 6).map fun j => (i,j)

theorem pair_mem (z : Pair) : z ∈ pairs := by
  obtain ⟨i,j⟩ := z
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩

structure Program where
  tape : Quad Tape
  factor : ℕ
  left : ℕ
  right : ℕ

namespace Program

def config (g : Program) : Config :=
  ⟨⟨g.tape.a.book,g.tape.b.book,g.tape.c.book,g.tape.d.book⟩,g.factor,g.left,g.right⟩

def plans (g : Program) (w : Quad Stream) :=
  g.tape.a.cert w.a && g.tape.b.cert w.b && g.tape.c.cert w.c && g.tape.d.cert w.d

def compile (g : Program) :=
  proper g.tape.a.rules && proper g.tape.b.rules &&
    proper g.tape.c.rules && proper g.tape.d.rules &&
    [0,1].all (fun i => pairs.all fun z => g.plans (chunk i z))

def PreparedAll (g : Program) (w : Quad Stream) :=
  g.tape.a.UsePlan w.a ∧ g.tape.b.UsePlan w.b ∧ g.tape.c.UsePlan w.c ∧ g.tape.d.UsePlan w.d

theorem prepared {g : Program} (h : g.compile) (f : ℕ) (z : Pair) :
    g.PreparedAll (chunk f z) := by
  simp only [compile,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,s⟩ := h
  have i : f%2 ∈ [0,1] := by simp; omega
  have m := List.all_eq_true.mp (List.all_eq_true.mp s _ i) z (pair_mem z)
  rw [show chunk (f%2) z = chunk f z by simp [chunk,cross]] at m
  simp only [plans,Bool.and_eq_true] at m
  exact ⟨validate_ok a m.1.1.1,validate_ok b m.1.1.2,validate_ok c m.1.2,validate_ok d m.2⟩

end Program
end CubicHP.Ratio.Frontier.Packed
