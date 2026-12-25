module
public import Ratio.BandPay

/-! Checks split into independent intervals of class indices. -/
@[expose] public section
namespace Ratio.Band
open Pack Lanes

def Range (f : ℕ → Bool) (a n : ℕ) := Pack.Valid f (a+·) n

theorem Range.merge {f a m n} (p : Range f a m) (q : Range f (a+m) n) :
    Range f a (m+n) := by
  intro i hi
  by_cases b : i < m
  · exact p i b
  · have t := q (i-m) (by omega)
    change f (a+m+(i-m)) = true at t
    rwa [show a+m+(i-m) = a+i by omega] at t

theorem Range.complete {f n} (h : Range f 0 n) :
    Pack.Valid f id n := fun i hi => by simpa using h i hi

def baseTest (X : Level) (i : ℕ) :=
  let a := get (X.read i) 0
  X.good i && (Nat.beq a 0 || (Nat.beq (field (stateData i) 3 1) 1 && decide (a ≤ 115)))

structure Base (X : Level) : Prop where
  count : X.count = 1
  uniform : solid width X.tags
  tag : get X.tags 0 = 1023
  start : Range (baseTest X) 0 7227

theorem Base.valid {X : Level} (b : Base X) : X.Valid :=
  ⟨by rw [b.count]; decide,b.uniform,fun i hi =>
    (Bool.and_eq_true_iff.mp (b.start.complete _ hi)).1⟩

theorem Base.real {X : Level} (b : Base X) : X.Real [] 0 := by
  have zero : 0 < X.count := by rw [b.count];decide
  refine ⟨zero,by rw [Level.pos,b.tag];rfl,?_⟩
  intro i z h
  obtain ⟨hi,_,low,rfl⟩ := b.valid.claim zero h
  have t : baseTest X i := b.start.complete _ hi
  simp only [baseTest,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,decide_eq_true_eq] at t
  obtain ⟨last,score⟩ := t.2.resolve_left (by omega)
  exact ⟨0,⟨i,.nil _,last⟩,by simp [Level.Bill,budget,right]; omega⟩

theorem checked {L : Links} (p : L.child.Valid) (s : L.parent.count ≤ width)
    (u : solid width L.parent.tags) (net : ∀ k, L.check k)
    (h : Range L.rowTest 0 7227) : L.Checked := by
  have g : L.parent.Valid := by
    refine ⟨s,u,?_⟩
    intro i hi
    have r : L.rowTest i := h.complete i hi
    simp only [Links.rowTest,Level.good,Bool.or_eq_true,Bool.and_eq_true] at r ⊢
    exact r.imp_right fun t => t.1.1.1
  exact ⟨⟨p,g,net⟩,h.complete⟩

end Ratio.Band
