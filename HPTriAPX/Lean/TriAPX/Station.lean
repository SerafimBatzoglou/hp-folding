module
public import TriAPX.Stripe

/-! Read a column once from the word and the fold. In particular, later
trials at that column cannot select new contact pairs. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {P : Plan w} {f : Fold w} {D : RoofData f} {C : Chord D.pair}
    {S : Stripe P}

structure Needs (w : Word) where
  disk : LocalUnit w → Prop
  right : ℕ → Prop
  left : ℕ → Prop

structure Needs.Met (N : Needs w) (P : Plan w) (f : Fold w) : Prop where
  disk : ∀ u, N.disk u → u.good f
  right : ∀ i, N.right i → i ∉ P.W.bad f
  left : ∀ i, N.left i → i ∉ P.V.bad f

variable {N : Needs w}

def Stripe.Uses (S : Stripe P) (N : Needs w) :=
  N.right S.ix ∧ N.left S.iy ∧ ∀ i, N.disk (S.item i)

theorem Stripe.Uses.intact (h : S.Uses N) (ok : N.Met P f) : S.Intact f :=
  ⟨ok.right _ h.1,ok.left _ h.2.1,fun i => ok.disk _ (h.2.2 i)⟩

structure Column (P : Plan w) where
  s : ℤ
  disk : LocalUnit w
  sized : disk.Sized P.e P.M
  index : ℕ
  hi : index < P.W.n
  approach : disk.approach P.W index s P.M P.T P.E P.e
  zone : P.zone disk

namespace Column
variable (A : Column P)

def Before (S : Stripe P) := ∀ x ∈ block w (P.W.copy S.ix), ∀ y ∈ block w (P.V.copy S.iy),
    max x y < A.disk.lo

def Uses (N : Needs w) := N.disk A.disk ∧ N.right A.index

def read (D : RoofData f) : Option (Site × ℤ) :=
  (A.disk.decode P.cap f).map fun B => (D.read P.E P.R B P.M,A.s)

variable (a : S.Active (D := D) C) (before : A.Before S) (ok : N.Met P f) (used : A.Uses N)

def working : Working a.journey :=
  have g := ok.disk _ used.1
  have got : A.disk.decode P.cap f = some (A.disk.unit P.cap f g) := by
    rw [LocalUnit.decode,dite_eq_left g]
  have h := A.disk.decoded P.cap P.tail got
  Working.from_supply a.journey P.cap h A.sized P.small
    (a.scene.band A.zone A.sized h) (P.front.fits a.scene.frame) A.hi
    (ok.right _ used.2) A.approach (before _ a.first _ a.second) (a.scene.upper A.zone)

theorem read_eq : A.read D = some ((A.working a before ok used).center,A.s) := by
  rw [read,LocalUnit.decode,dite_eq_left (ok.disk _ used.1)]
  rfl

end Column

structure Station (S : Stripe P) where
  i : Fin S.n
  L : Column P
  A : Column P
  H : Column P
  preL : L.Before S
  preA : A.Before S
  preH : H.Before S
  left : L.s+40*P.M ≤ A.s
  right : A.s+40*P.M ≤ H.s

namespace Station
variable (T : Station S)

def Uses (N : Needs w) := T.L.Uses N ∧ T.A.Uses N ∧ T.H.Uses N
def Due (u : ℤ) := S.Due T.i T.A.s u
def Ahead (V : Station S) := T.H.s+40*P.M ≤ V.A.s

structure Observed (D : RoofData f) {R : Transit P.M P.m} (V : Trial R) (u : ℤ) : Prop where
  column : V.s = T.A.s
  reading : T.A.read D = some (V.o,V.s)
  post : V.post = T.H.s
  lead : V.lead
  schedule : V.schedule u

theorem observe (a : S.Active (D := D) C) (ok : N.Met P f) (used : T.Uses N)
    {u : ℤ} (range : -500000*P.M ≤ u ∧ u ≤ 500000*P.M) (due : T.Due u) :
    ∃ V : Trial a.journey.row, T.Observed D V u := by
  obtain ⟨V,b,c,d,_,l,t⟩ := Journey.trial (J := a.journey) P.tail a.tests rfl T.i (a.band T.i)
    (T.L.working a T.preL ok used.1) (T.A.working a T.preA ok used.2.1)
    (T.H.working a T.preH ok used.2.2) T.left T.right range (a.scheduled due)
  refine ⟨V,b,?_,d,l,t⟩
  rw [b,c]
  exact T.A.read_eq a T.preA ok used.2.1

theorem Observed.ahead {T U : Station S} {R : Transit P.M P.m} {V Z : Trial R}
    {u z : ℤ} (a : T.Observed D V u) (b : U.Observed D Z z) (h : T.Ahead U) : V.ahead Z := by
  rw [Trial.ahead,a.post,b.column]
  exact h

end Station
end TriAPX
