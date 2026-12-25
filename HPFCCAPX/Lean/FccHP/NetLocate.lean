module

public import FccHP.NetPins

/-! Bounds-checked tape addresses. The offset can be negative at the left endpoint. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {K R J N : S → ℕ} (idx : Cell D ≃ Fin d)

theorem locate {i : S → ℤ} (p : Params C K R)
    (q : Num C 6 (fun s => ((R s : ℤ) + i s).toNat)) :
    Num C 8 (fun s => (loc (R s) (i s)).val) := by
  have z := q.lt ((p.r.add p.r).add (const C 1))
  refine ((q.mul z).widen (by decide : _ ≤ 8)).congr ?_
  intro s
  unfold loc flag
  split <;> simp

theorem readAt (p : Params C K R) (q : Num C 0 N) :
    Num C 8 (fun s => (loc (R s) (N s)).val) :=
  locate (i := fun s => N s) p (((p.r.add q).widen (by decide : _ ≤ 6)).congr
    (fun _ => by omega))

theorem near {x : ∀ s, Axis (R s)} {i : S → Fin d}
    (p : Params C K R) (a : Num C 4 (fun s => (x s).val))
    (q : Num C 0 (fun s => (i s).val)) :
    Num C 8 (fun s => (loc (R s) (offset (R s) (x s)+shift D (idx.symm (i s)))).val) := by
  have z := Net.table (j := i) (fun y => (shift D (idx.symm y)).toNat) q
  have w := Net.table (j := i) (fun y => (-(shift D (idx.symm y))).toNat) q
  apply locate (i := fun s => offset (R s) (x s)+shift D (idx.symm (i s))) p
  refine (((a.add z).sub w).widen (by decide : _ ≤ 6)).congr ?_
  intro s
  unfold offset
  omega
end FccHP.Net
