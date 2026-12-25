module

public import CubicHP.Strips

/-! At an event the active path, one reversal in the previous
    interval and one in the next use exactly three nominal gaps. -/
@[expose] public section
namespace CubicHP.Build

def shuttle (x : ℤ) (a b c : Rail) :=
  front x a ++ mid x a ++ (mid x b).reverse ++ mid x c ++ back x c

theorem shuttle_connect (x : ℤ) {a b c : Rail} (h : alongX a b) (k : alongX b c) :
    Connect (shuttle x a b c) (gap 4) (x,a) (x+14,c) := by
  have s := (front_trace x a).append (mid_trace x a)
    (by simpa only [show x+4+1 = x+5 by omega] using ahead (x+4) a)
  have t := s.append (mid_trace x b).rev (lateral h _)
  have u := t.append (mid_trace x c) (lateral k _)
  have v := u.append (back_trace x c)
    (by simpa only [show x+9+1 = x+10 by omega] using ahead (x+9) c)
  exact ⟨_,_,v,ahead x a,by simpa only [show x+13+1 = x+14 by omega] using ahead (x+13) c⟩

theorem shuttle_partition (x : ℤ) (a b c : Rail) :
    bag (shuttle x a b c) + bag (high x c b) + bag (low (x+14) b a) =
      bag (straight x a 2) + bag (straight x b 2) + bag (straight x c 2) := by
  simp only [shuttle,high,low,add_sub_cancel_right,strips,bag_append,bag_rev]
  ac_rfl

end CubicHP.Build
