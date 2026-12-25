module

public import FccHP.NetIndex

/-! Arithmetic of row lengths and starts in the simulation table. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {K R J N : S → ℕ} (idx : Cell D ≃ Fin d)

theorem Params.rows (p : Params C K R) (d : ℕ) :
    Num C 3 (fun s => (R s+R s+1)*d) :=
  (((p.r.add p.r).add (const C 1)).mul (const C d))

theorem extraSize (p : Num C 2 K) :
    Num C 3 (fun s => extra (K s)) :=
  (const C 1).add ((p.add (const C 1)).mul (const C (1+1)))

theorem Params.bootSize (p : Params C K R) (d : ℕ) :
    Num C 6 (fun s => initGates (R s) d (K s)) :=
  (p.rows d).add ((p.k.add (const C 1)).mul ((const C d).mul (extraSize p.k)))

theorem Params.start (p : Params C K R) (d : ℕ) (j : Num C 2 J) :
    Num C 6 (fun s => base d (K s) (R s) (J s)) :=
  (p.bootSize d).add (j.mul ((p.rows d).mul (const C (Flat.cost d))))

theorem slotIndex {x : ∀ s, Axis (R s)} (p : Params C K R)
    (a : Num C 8 (fun s => (x s).val))
    {j : ∀ s, Fin (K s+1)} (b : Num C 0 (fun s => (j s).val)) :
    Num C 8 (fun s => flag (slot (C.u s) (R s) (j s) = x s)) := by
  have z := (((const C 2).mul (lengths C).1).add (const C 1))
  refine (a.eq ((p.r.add z).add b)).congr ?_
  intro s
  apply if_congr _ rfl rfl
  rw [slot_iff _ (p.bound s),Layout.start_eq]
  unfold offset
  omega
end FccHP.Net
