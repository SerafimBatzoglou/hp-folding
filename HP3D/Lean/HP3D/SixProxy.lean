module

public import HP3D.SixEnds

/-! A signed proxy for marks on any interval of chunks. Its lower bound is usable even if special runs cluster. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace MaskRows

def proxy (f : Bool) : Price
  | .run m =>
    let q := (Field.cuts.value m:ℝ)
    if f then (if m=3 then 1 else 0) - 1 + q/2 else q
  | _ => 0

theorem proxy_continues (f : Bool) : Continues (proxy f) := by
  refine ⟨0,fun m h => ?_⟩
  have g := Field.increment .cuts m h
  rw [show Field.cuts.slope=0 from rfl,add_zero] at g
  simp [proxy,g,show m≠3 by omega,show m≠0 by omega]

theorem charge_limit (f : Bool) (m : ℕ) :
    selected (proxy f) m ≤ 2 ∧ selected (proxy f) m ≤ width m := by
  by_cases a : 3 ≤ m
  · let c := Parse.raw m a
    have g := c.counts
    have d : Field.cuts.value m ≤ 2 := by
      change Field.cuts.value c.m ≤ 2
      rw [← g]; have := Returns.bit c.cutL; have := Returns.bit c.cutR; omega
    have n : 2 ≤ width m := c.wide
    have t : (Field.cuts.value m:ℝ) ≤ 2 := by exact_mod_cast d
    have u : (2:ℝ) ≤ width m := by exact_mod_cast n
    simp only [selected,a,ite_true,proxy]
    split_ifs <;> constructor <;> linarith only [t,u]
  simp [selected,a]

theorem proxy_sum (l : List Chunk) (f : Bool) :
    (l.map (fun c => proxy f (.run c.m))).sum =
      if f then (tally special l:ℝ) - l.length + tally cuts l/2 else (tally cuts l:ℝ) := by
  induction l with
  | nil => simp [tally]
  | cons c l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    have g : Field.cuts.value c.m = cuts c := c.counts.symm
    cases f <;> simp [proxy,g,tally_cons,special]; ring

theorem proxy_count {l : List Chunk} {d : Bool} (h : Planned l d) (f : Bool) :
    (l.map (fun c => proxy f (.run c.m))).sum ≤ tally (number f) l + (1:ℝ) := by
  rw [proxy_sum]
  have z := (refunds h).2
  have g := Nat.cast_le (α:=ℝ) |>.mpr z
  push_cast at g
  cases f <;> simp [number]; linarith only [g]

theorem trimmed {l : List Chunk} {d : Bool} (h : Planned l d)
    {a b c : Gaps} (e : (sizes 1 (a++b++c)).filter active = l.map Chunk.m)
    {x s : ℕ} (i : x ≤ Columns.span a) (j : Columns.span (a++b) ≤ x+s) (f : Bool) :
    Runs.total (sizes 1 b) (proxy f) ≤ rangeHits f l x s + (5:ℝ) := by
  rcases groups (p:=proxy f) (fun m => (charge_limit f m).1) e with g|⟨u,v,w,rfl,p,q,t⟩
  · linarith only [g,Nat.cast_nonneg (α:=ℝ) (rangeHits f l x s)]
  obtain ⟨r,b⟩ := Planned.mid u w h
  have z := Nat.cast_le (α:=ℝ) |>.mpr (hits_ge (i.trans p) (q.trans j) (c:=w) f)
  linarith only [z,t,proxy_count b f]

end MaskRows
end

end Tiles

end HP3D.Profile.Runs
