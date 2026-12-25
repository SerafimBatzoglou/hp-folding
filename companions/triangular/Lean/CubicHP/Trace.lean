module

public import CubicHP.Core

/-! Track a sequence of labeled lattice sites in reading order.
    A separate multiset argument controls global self-avoidance. -/
@[expose] public section
namespace CubicHP.Build

abbrev Rail := ℤ × ℤ
abbrev Cell := Letter × Site
abbrev Piece := List Cell

def alongX (a b : Rail) := Adj (0,a) (0,b)

theorem lateral {a b : Rail} (h : alongX a b) (x : ℤ) : Adj (x,a) (x,b) := by
  simpa only [alongX,Adj,Prod.mk_sub_mk,sub_self] using h

theorem ahead (x : ℤ) (a : Rail) : Adj (x,a) (x+1,a) := by
  simpa only [Prod.mk_add_mk,show ((0,0) : Rail) = 0 from rfl,add_zero] using
    adj_add (show (1,0,0) ∈ dirs by decide) (x,a)

def bag (p : Piece) : Multiset Cell := p

theorem bag_append (p r : Piece) : bag (p ++ r) = bag p + bag r :=
  (Multiset.coe_add p r).symm

theorem bag_rev (p : Piece) : bag p.reverse = bag p := Multiset.coe_reverse p

structure Trace (p : Piece) (w : Word) (a b : Site) : Prop where
  spells : p.map Prod.fst = w
  start : (p.map Prod.snd).head? = some a
  stop : (p.map Prod.snd).getLast? = some b
  unit : (p.map Prod.snd).IsChain Adj

variable {p r : Piece} {w v : Word} {a b c d : Site}

theorem Trace.append (h : Trace p w a b) (k : Trace r v c d) (step : Adj b c) :
    Trace (p ++ r) (w ++ v) a d := by
  constructor
  · rw [List.map_append,h.spells,k.spells]
  · rw [List.map_append,List.head?_append,h.start]; rfl
  · rw [List.map_append,List.getLast?_append,k.stop]; rfl
  · rw [List.map_append]
    apply h.unit.append k.unit
    simp only [h.stop,k.start,Option.mem_def,Option.some.injEq]
    rintro _ rfl _ rfl
    exact step

theorem Trace.rev (h : Trace p w a b) : Trace p.reverse w.reverse b a := by
  constructor
  · rw [List.map_reverse,h.spells]
  · rw [List.map_reverse,List.head?_reverse,h.stop]
  · rw [List.map_reverse,List.getLast?_reverse,h.start]
  · rw [List.map_reverse,List.isChain_reverse,List.isChain_iff_getElem]
    exact fun i hi => adj_symm (h.unit.getElem i hi)

theorem Trace.change (h : Trace p w a b) {w' : Word} {a' b' : Site}
    (word : w = w') (left : a = a') (right : b = b') : Trace p w' a' b' :=
  word ▸ left ▸ right ▸ h

end CubicHP.Build
