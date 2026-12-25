module

public import SquareFold.ReturnOrder
public import SquareFold.ReturnPair

/-! Charge one less for an outgoing block only at a possible
predecessor of a marked Y head. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP SquareFold.Units
open Replay (blockCost)
open scoped Classical
noncomputable section

def exposed (s t : Finset ℤ) :=
  (reflect (-1) (heads t)).filter fun x =>
    ∃ y ∈ Bonus.hits t s, Cuts.NextY (heads s) (reflect (-1) (heads t)) x (-1-y)

def saving (s t : Finset ℤ) (p : ℤ × ℤ) : ℤ :=
  if p.2 ∈ exposed s t then 0 else 1

def improved (s t : Finset ℤ) (p : ℤ × ℤ) : ℤ :=
  if volume s t p = 0 then 0 else blockCost true (volume s t p) + saving s t p

variable {s t : Finset ℤ} {w : Word} {b : Board w} {n k H : ℤ} {p q : ℤ × ℤ}
  {X Y : Finset ℤ}

theorem exposed_count (s t : Finset ℤ) :
    ((exposed s t).card:ℤ) ≤ (marks s t).card - ((both t s).card:ℤ) := by
  have nxt : ∀ x ∈ exposed s t, ∃ y ∈ Bonus.hits t s,
      Cuts.NextY (heads s) (reflect (-1) (heads t)) x (-1-y) :=
    fun _ m => (Finset.mem_filter.mp m).2
  choose! f mem pair using nxt
  have le : (exposed s t).card ≤ (Bonus.hits t s).card := by
    apply Finset.card_le_card_of_injOn f mem
    intro x i y j e
    have a := pair x i
    rw [e] at a
    exact a.unique (pair y j)
  have z := Bonus.hits_card t s
  rw [marks_symm t s] at z
  exact (Int.ofNat_le.mpr le).trans_eq z

theorem saving_le (s t : Finset ℤ) (p : ℤ × ℤ) : saving s t p ≤ 1 := by
  unfold saving
  split <;> decide

theorem Ended.back (e : Ended b true X Y H) (a : Before s t b.n k q X Y)
    (next : Cuts.NextY (heads s) (reflect (-1) (heads t)) p.2 q.2) :
    Return b s t k q (H+saving s t p) := by
  unfold saving
  split
  · rw [add_zero]
    exact .plain (e.resume a.1 a.2)
  rename_i h
  apply e.more a
  intro m
  exact h (Finset.mem_filter.mpr ⟨next.1,-1-q.2,m,by simpa using next⟩)

def FirstBack (b : Board w) (s t : Finset ℤ) (k start : ℤ) : Prop :=
  (fiber s t k = ∅ → 5 < start → Earned b start) ∧
    ∀ q, Belongs s t k q → Earliest s t k q → Return b s t k q start

def AfterBack (b : Board w) (s t : Finset ℤ) (k : ℤ) (p : ℤ × ℤ) (amount : ℤ) : Prop :=
  (∀ q, Adjacent s t k p q → ∀ H, Done b true s t k p H →
    Return b s t k q (H+amount)) ∧
  (Belongs s t k p → ∀ H, Return b s t k p H →
    5 < H+price true s t p+amount → Earned b (H+price true s t p+amount))

theorem no_first (f : Frame s t b.n b.hit) : FirstBack b s t k 0 :=
  ⟨by intro _ h; omega,fun _ i a => .plain (.start ((i.opens f).mpr a))⟩

theorem no_after (f : Frame s t b.n b.hit) : AfterBack b s t k p 0 := by
  constructor
  · intro q a H h
    rw [add_zero]
    exact .plain (a.direct f h)
  intro i H h
  rw [add_zero]
  exact h.close f i

theorem Routing.opening (r : Routing b s t) (f : Frame s t b.n b.hit)
    (i : p.1 ∈ heads s) (j : p.2 ∈ reflect (-1) (heads t))
    (move : Cuts.boundary (heads s) (reflect (-1) (heads t)) p) :
    FirstBack b s t (Cuts.destination (heads s) (reflect (-1) (heads t)) p)
      (improved s t p) := by
  unfold improved
  split
  · exact no_first f
  rename_i a
  obtain ⟨U,V,h,z,front⟩ := r.moved p i j move (Nat.pos_of_ne_zero a)
  rw [z]
  exact ⟨fun _ _ => (h.beginBlock true).extra.reduce (by have := saving_le s t p; omega),
    fun q v e => (h.beginBlock true).back (front q v e) ((transfer f i j move).nextY f v e)⟩

theorem Routing.after (r : Routing b s t) (f : Frame s t b.n b.hit)
    (i : Belongs s t k p) :
    AfterBack b s t k p (keep (heads s) (reflect (-1) (heads t)) (improved s t) p) := by
  unfold keep
  split
  · exact no_after f
  rename_i stay
  unfold improved
  split
  · exact no_after f
  rename_i a
  obtain ⟨U,V,h,z,g,adj⟩ := r.kept k p i stay (Nat.pos_of_ne_zero a)
  rw [z]
  constructor
  · intro q d H prev
    rw [← add_assoc]
    exact (h.after f i prev g.1 g.2).back (adj q d) (d.nextY f)
  intro _ H hist _
  have prev := hist.pay f i (g.room f i h)
  exact (h.after f i prev g.1 g.2).extra.reduce (by have := saving_le s t p; omega)

end
end SquareFold.Sites
