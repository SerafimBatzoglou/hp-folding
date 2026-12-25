module
public import TriAPX.BlockTime

/-! Enumerate ordered pairs of word indices. All pair searches are
empty when the word is empty. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

def edgeNum (w : Word) : Numbering (Edge w) := ⟨w.length*w.length,finProdFinEquiv⟩

structure Ends {U R : Type} (k : U → R) (x : U → Tape)
    {w : U → Word} (e : ∀ u, Edge (w u)) : Prop where
  left : Count k x (fun u => (e u).1.val)
  right : Count k x (fun u => (e u).2.val)

def Pool {U R : Type} (k : U → R) (x : U → Tape) {w : U → Word}
    (S : ∀ u, Finset (Edge (w u))) :=
  ∀ (W : Type) (g : W → U) (z : W → Tape) (j : ∀ t, Edge (w (g t))),
    Fast (fun t => k (g t)) z (fun t => x (g t)) →
    Ends (fun t => k (g t)) z j →
    Check (fun t => k (g t)) z (fun t => j t ∈ S (g t))

variable {U V R : Type} {k : U → R} {x : U → Tape} {w : U → Word}
  {a b : ∀ u, Edge (w u)} {S : ∀ u, Finset (Edge (w u))}

theorem Ends.pull (h : Ends k x a) {g : V → U} {z : V → Tape}
    (src : Fast (fun v => k (g v)) z (fun v => x (g v))) :
    Ends (fun v => k (g v)) z (fun v => a (g v)) :=
  ⟨Pins.count_from h.left src,Pins.count_from h.right src⟩

theorem Ends.rank (h : Ends k x a) (n : Count k x (fun u => (w u).length)) :
    Count k x (fun u => rankEdge (a u)) := (h.left.mul n).add h.right

theorem Ends.index (n : Count k x (fun u => (w u).length))
    (h : Count k x (fun u => ((edgeNum (w u)).idx (a u)).val)) : Ends k x a := by
  have p : ∀ u, 0 < (w u).length := fun u => Nat.zero_lt_of_lt (a u).1.isLt
  have e (u) := finProdFinEquiv.symm_apply_apply (a u)
  constructor
  · exact (h.div n p).congr fun u => congrArg (fun r => r.1.val) (e u)
  exact (h.modulo n p).congr fun u => congrArg (fun r => r.2.val) (e u)

namespace Pool
variable (h : Pool k x S)
include h

theorem pull {g : V → U} {z : V → Tape}
    (src : Fast (fun v => k (g v)) z (fun v => x (g v))) :
    Pool (fun v => k (g v)) z (fun v => S (g v)) :=
  fun W f y j t => h W (g ∘ f) y j (t.trans (src.pull f))

theorem mem (t : Ends k x a) : Check k x (fun u => a u ∈ S u) :=
  h U id x a (.refl _ _) t

theorem card (n : Count k x (fun u => (w u).length)) :
    Count k x (fun u => (S u).card) :=
  checkCard (fun u => edgeNum (w u)) S (n.mul n)
    (fun W g z j t a => h W g z j t (Ends.index (Pins.count_from n t) a))

theorem nonempty (n : Count k x (fun u => (w u).length)) :
    Check k x (fun u => (S u).Nonempty) :=
  (Check.lt (.const _ _ 0) (h.card n)).iff fun _ => card_pos

end Pool
end TriAPX.Program
