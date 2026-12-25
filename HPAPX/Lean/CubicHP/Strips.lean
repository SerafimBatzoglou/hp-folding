module

public import CubicHP.Connect

/-! The thirteen sites strictly between two consecutive triples
    at a nominal two split into strips of lengths four, five, four.
    Coordinates are relative to the last H of the earlier triple. -/
@[expose] public section
namespace CubicHP.Build
open Letter

def front (x : ℤ) (a : Rail) := bar (x+1) a [P,P,P,H]
def mid (x : ℤ) (a : Rail) := bar (x+5) a [H,P,P,P,H]
def back (x : ℤ) (a : Rail) := bar (x+10) a [H,P,P,P]

theorem front_trace (x : ℤ) (a : Rail) :
    Trace (front x a) [P,P,P,H] (x+1,a) (x+4,a) := by
  apply (bar_trace (x+1) a (w := [P,P,P,H]) (by decide)).change rfl rfl
  exact Prod.ext (by simp; omega) rfl

theorem mid_trace (x : ℤ) (a : Rail) :
    Trace (mid x a) [H,P,P,P,H] (x+5,a) (x+9,a) := by
  apply (bar_trace (x+5) a (w := [H,P,P,P,H]) (by decide)).change rfl rfl
  exact Prod.ext (by simp; omega) rfl

theorem back_trace (x : ℤ) (a : Rail) :
    Trace (back x a) [H,P,P,P] (x+10,a) (x+13,a) := by
  apply (bar_trace (x+10) a (w := [H,P,P,P]) (by decide)).change rfl rfl
  exact Prod.ext (by simp; omega) rfl

theorem strips (x : ℤ) (a : Rail) :
    straight x a 2 = front x a ++ mid x a ++ back x a := by
  have eq : gap 2 = [P,P,P,H] ++ [H,P,P,P,H] ++ [H,P,P,P] := rfl
  rw [straight,eq,bar_append,bar_append]
  unfold front mid back
  rw [show x+1+([P,P,P,H] ++ [H,P,P,P,H] : Word).length = x+10 by simp; omega,
    show x+1+([P,P,P,H] : Word).length = x+5 by simp; omega]

def high (x : ℤ) (c b : Rail) := front x c ++ (front x b).reverse

def low (y : ℤ) (b a : Rail) := (back (y-14) b).reverse ++ back (y-14) a

theorem high_connect (x : ℤ) {c b : Rail} (h : alongX c b) :
    Connect (high x c b) (gap 1) (x,c) (x,b) :=
  ⟨_,_,(front_trace x c).append (front_trace x b).rev (lateral h _),
    ahead _ _,adj_symm (ahead _ _)⟩

theorem low_connect (y : ℤ) {b a : Rail} (h : alongX b a) :
    Connect (low y b a) (gap 1) (y,b) (y,a) := by
  have step (r : Rail) : Adj (y-14+13,r) (y,r) := by
    simpa only [show y-14+13+1 = y by omega] using ahead (y-14+13) r
  exact ⟨_,_,(back_trace (y-14) b).rev.append (back_trace _ a) (lateral h _),
    adj_symm (step b),step a⟩

end CubicHP.Build
