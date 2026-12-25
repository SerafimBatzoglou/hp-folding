module

public import CubicHP.StripTime

/-! Fold both height parities into the same ordered pair of short
turns. The two clocks are individually reversed at odd height. -/
@[expose] public section
namespace CubicHP.Ratio.Double.Tip
open Weave

def Clear (p : Site) := 0 ≤ X p ∧ 0 ≤ Y p ∧ -1 ≤ X p-Y p ∧ X p-Y p ≤ 2 ∧
  (2 ≤ X p ∨ 1 ≤ Y p)

structure Path (o : Bool) (d : ℕ) (f : Line) : Prop extends Trail f 0 d where
  start : f 0 = peg o false 0
  finish : f d = peg (!o) true 0
  clear : ∀ i, 0 < i → i < d → Clear (f i)

def put (h : ℕ) (p : Site) : Site :=
  let m : ℤ := last h false
  if h%2 = 1 then (m+Y p,m+X p-1,1-Z p) else (m+X p,m+Y p,Z p)

def rank (h l k j : ℕ) := if h%2 = 1 then l+(k-j) else l+j
def lag (h s t i : ℕ) := if h%2 = 1 then t-i else i-s
def clock (h : ℕ) (o : Bool) (k : ℕ) (a : Clock) (j : ℕ) :=
  let l := last h o
  lag h (a l) (a (l+k)) (a (rank h l k j))

def insertPath (h : ℕ) (o : Bool) (k : ℕ) (a : Clock) (f : Line) : Line :=
  let l := last h o
  fun i => put h (f (lag h (a l) (a (l+k)) i))

structure Window (h : ℕ) (o : Bool) (k : ℕ) (a : Clock) (n : ℕ) : Prop where
  height : 4 ≤ h
  asc : Asc a n
  endAt : n-last h (!o) = last h o+k

structure Regular (a : Clock) (k : ℕ) : Prop extends Asc a k where
  zero : a 0 = 0

variable {h n i j k l s t : ℕ} {p q : Site} {o : Bool} {a : Clock} {f : Line}

theorem put_inj (h : ℕ) : Function.Injective (put h) := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩
  unfold put
  split <;> simp [X,Y,Z]
  omega

theorem put_adj (h : ℕ) (e : Adj p q) : Adj (put h p) (put h q) := by
  by_cases w : h%2 = 1
  · have r := (show ∀ d ∈ dirs, (Y d,X d,-Z d) ∈ dirs by decide) _ e
    have b : put h q - put h p = (Y (q-p),X (q-p),-Z (q-p)) := by
      simp [put,w,X,Y,Z,Prod.mk_sub_mk]
    unfold Adj
    rwa [b]
  have b : put h q - put h p = q-p := by
    ext <;> simp [put,w,X,Y,Z]
  unfold Adj
  rwa [b]

theorem Clear.far (c : Clear p) (u : 4 ≤ h) : Far h (put h p) := by
  have odd : h%2 = 1 → h/2 = (h-1)/2 := by omega
  unfold Clear at c
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
    by_cases e : h%2 = 1 <;> simp [put,last,e,X,Y,Z] at * <;> omega

theorem put_left (u : 4 ≤ h) (o : Bool) :
    put h (if h%2 = 1 then peg (!o) true 0 else peg o false 0) =
      peg o false (last h o) := by
  cases o <;> by_cases e : h%2 = 1 <;> simp [put,e,last,peg,X,Y,Z] <;> omega

theorem put_right (u : 4 ≤ h) (o : Bool) :
    put h (if h%2 = 1 then peg o false 0 else peg (!o) true 0) =
      peg (!o) true (last h (!o)) := by
  cases o <;> by_cases e : h%2 = 1 <;> simp [put,e,last,peg,X,Y,Z] <;> omega

theorem rank_mem (h l : ℕ) (r : j ≤ k) :
    l ≤ rank h l k j ∧ rank h l k j ≤ l+k ∧
    (0 < j ∧ j < k → l < rank h l k j ∧ rank h l k j < l+k) := by
  unfold rank; split <;> omega

theorem rank_inj (a : i ≤ k) (b : j ≤ k) (e : rank h l k i = rank h l k j) : i = j := by
  unfold rank at e; split at e <;> omega

theorem clock_span (h k : ℕ) (a : Clock) (o : Bool) :
    clock h o k a k = a (last h o+k)-a (last h o) := by
  by_cases e : h%2 = 1 <;> simp [clock,lag,rank,e]

theorem at_mark (h k j : ℕ) (a : Clock) (o : Bool) (f : Line) :
    insertPath h o k a f (a (rank h (last h o) k j)) = put h (f (clock h o k a j)) := rfl

namespace Window
variable (w : Window h o k a n)
include w

theorem bound : last h o+k ≤ n := by have := w.endAt; omega

theorem regular : Regular (clock h o k a) k := by
  let l := last h o
  have le : l+k ≤ n := w.bound
  have val (i) (r : i ≤ k) : clock h o k a i % 2 = 0 := by
    obtain ⟨b,c,_⟩ := rank_mem h l r
    have := w.asc.mono b (c.trans le)
    have := w.asc.mono c le
    have := w.asc.parity (rank h l k i) l (by omega) (by omega)
    have := w.asc.parity (rank h l k i) (l+k) (by omega) le
    change lag h (a l) (a (l+k)) (a (rank h l k i)) % 2 = 0
    unfold lag; split <;> omega
  refine ⟨⟨fun i j r s => (val i r).trans (val j s).symm,?_⟩,?_⟩
  · intro i j b c
    by_cases e : h%2 = 1
    · have := w.asc.strict (l+(k-j)) (l+(k-i)) (by omega) (by omega)
      have := w.asc.mono (i := l+(k-i)) (by omega) le
      simp [clock,lag,rank,e,← show l = last h o from rfl]
      omega
    have := w.asc.strict (l+i) (l+j) (by omega) (by omega)
    have := w.asc.mono (i := l) (j := l+i) (by omega) (by omega)
    simp [clock,lag,rank,e,← show l = last h o from rfl]
    omega
  by_cases e : h%2 = 1 <;> simp [clock,lag,rank,e]

end Window
end CubicHP.Ratio.Double.Tip
