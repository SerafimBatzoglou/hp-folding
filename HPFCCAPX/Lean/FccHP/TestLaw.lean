module

public import FccHP.DecodeTests

/-! The data needed at a single internal cut. A turn is tested
against every possible partner in the entire binary word. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {w : Word} {l m r s t o e a b c d i j : ℕ}
  {A B C : ℕ → Idx w} {x y : Idx w} {xs ys : List (Tag (period bits))}
variable {role : Role} {low high : Idx w → Prop}

def Normal (pos : 0 < bits) (s : ℕ) (x : Idx w) :=
  ∃ y : Idx w, Center y ∧
    (seven bits pos).Connects x (calendar bits pos s) y (calendar bits pos (s+1)).flip

def Reversal (pos : 0 < bits) (s : ℕ) (x y : Idx w) :=
  Center y ∧ (seven bits pos).Connects x (calendar bits pos s) y (calendar bits pos s)

theorem Normal.no_reverse (n : Normal pos s x) (t : Reversal pos s x y) : False := by
  obtain ⟨_,mid,g⟩ := n
  have e := (t.2.unique g t.1 mid).2
  exact Bool.noConfusion (show true = false from congrArg Tag.plus e)

theorem pass_normal (p : Course pos l r o e i j A) (lo : l ≤ s) (hi : s+1 < r) :
    Normal pos s (A s) :=
  ⟨_,p.pass.mid _ (by omega) (by omega),p.pass.step _ lo (by omega)⟩

structure TestData (pos : 0 < bits) (s : ℕ) (role : Role)
    (low high : Idx w → Prop) (u : Triple w) : Prop where
  need : role = .borrower →
    low u.other ∧ high u.one ∧ high u.two ∧
      (seven bits pos).Opening (calendar bits pos) (108*bits) s u.other u.one u.two u.three
  gives : ∀ x y, low x → Reversal pos s x y →
    role = .donor ∧ low u.one ∧ low u.three ∧
    (seven bits pos).Closing (calendar bits pos) s u.one u.two u.three u.other ∧
    ((x = u.one ∧ y = u.two) ∨ (x = u.two ∧ y = u.one))
  /-- The two lists read by the outgoing lookup have one and three
  entries, in this exact order in the printed word. -/
  order : role = .borrower →
    (∀ x, low x ↔ x = u.other) ∧
    (∀ x, high x ↔ x = u.one ∨ x = u.two ∨ x = u.three) ∧
    u.one.val < u.two.val ∧ u.two.val < u.three.val
  first : role = .donor → low u.one

def Law (pos : 0 < bits) (s : ℕ) (role : Role) (low high : Idx w → Prop) :=
  ∃ u : Triple w, TestData pos s role low high u

theorem law_neutral (free : role ≠ .borrower) (witness : low x)
    (steps : ∀ y, low y → Normal pos s y) : Law pos s role low high :=
  ⟨⟨x,x,x,x⟩,fun e => (free e).elim,fun _ _ m t => ((steps _ m).no_reverse t).elim,
    fun e => (free e).elim,fun _ => witness⟩

theorem law_donor {z v : Idx w}
    (row : ∀ u, low u ↔ u = x ∨ u = y ∨ u = z)
    (cx : Center x) (cy : Center y)
    (donor : (seven bits pos).Closing (calendar bits pos) s x y z v) :
    Law pos s .donor low high := by
  refine ⟨⟨x,y,z,v⟩,by intro e; contradiction,?_,by intro e; contradiction,
    fun _ => (row x).mpr (.inl rfl)⟩
  intro u k mem rev
  refine ⟨rfl,(row _).mpr (.inl rfl),(row _).mpr (.inr (.inr rfl)),donor,?_⟩
  rcases (row u).mp mem with rfl|rfl|rfl
  · exact .inl ⟨rfl,(rev.2.unique donor.turn rev.1 cy).1⟩
  · exact .inr ⟨rfl,(rev.2.unique donor.turn.symm rev.1 cx).1⟩
  · have next : Normal pos s u := ⟨v,donor.1,donor.2.1⟩
    exact (next.no_reverse rev).elim

end FccHP.Seven
