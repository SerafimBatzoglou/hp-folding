module

public import HP3D.StripToll

/-! A move includes an outgoing gap list. Its outgoing payment is required only when the next move is present. Neighbor tests suffice when grouping moves. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

structure Move where
  a : Gaps
  exit : Gaps
  x : ℤ
  y : ℤ
  n : ℕ
  more : ℤ → Finset Site
  k : ℕ
  r : ℕ
  toll : ℕ
  leaves : 0 < exit.length
  path : ∀ z, Section a x y z n (more z) k r

namespace Move
variable {p q t : Move}

def Next (p q : Move) :=
  ∀ z, Joint p.exit p.y q.x (z+p.n) (p.more z) (q.more (z+p.n)) p.toll

def word (p : Move) := p.a++p.exit
def amount (p : Move) := p.r+p.toll

def attach (v : Next p q) : Move where
  a := p.a++p.exit++q.a
  exit := q.exit
  x := p.x
  y := q.y
  n := p.n+q.n
  more := fun z => p.more z ∪ q.more (z+p.n)
  k := p.k+134+q.k
  r := p.r+p.toll+q.r
  toll := q.toll
  leaves := q.leaves
  path z := (p.path z).join (q.path (z+p.n)) (v z)

theorem prior (v : Next p q) (u : Next t p) : Next t (attach v) := by
  intro z
  exact (u z).mono (Subset.refl _) subset_union_left le_rfl

theorem later (v : Next p q) (u : Next q t) : Next (attach v) t := by
  intro z
  change Joint q.exit q.y t.x (z+((p.n+q.n:ℕ):ℤ)) (p.more z ∪ q.more (z+p.n))
    (t.more (z+((p.n+q.n:ℕ):ℤ))) q.toll
  rw [Nat.cast_add,← add_assoc]
  exact (u (z+p.n)).mono subset_union_right (Subset.refl _) le_rfl

theorem word_attach (v : Next p q) : (attach v).word=p.word++q.word := by
  simp only [word,attach,List.append_assoc]

theorem amount_attach (v : Next p q) : (attach v).amount=p.amount+q.amount := by
  simp only [amount,attach,Nat.add_assoc]

structure Pair extends Move where
  left : x=0
  right : y=0
  short : n ≤ 6

def pair (v : Next p q) (l : p.x=0) (r : q.y=0) (m : p.n ≤ 3) (s : q.n ≤ 3) :
    Pair := ⟨attach v,l,r,by change p.n+q.n ≤ 6; omega⟩

def ticket (p : Pair) : Ticket :=
  ⟨p.word,p.n,p.amount,by unfold word; rw [List.length_append]; have := p.leaves; omega,
    (p.path 0).pos,p.short⟩

def Legal (D : ℕ) (p : Pair) := p.amount ≤ D ∧ p.k+134 ≤ D

def Follows (p q : Pair) := Next p.toMove q.toMove

end Move
end

end HP3D.Profile.Runs.Strip
