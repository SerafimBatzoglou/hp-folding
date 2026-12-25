module

public import FccHP.NetInitial

/-! Random access to either the variable-size initial layer or a uniform transition layer. No recursion on the number of steps. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {K R J N : S → ℕ} (idx : Cell D ≃ Fin d)
variable {x : ∀ s, Pins D (R s)}

theorem initial (p : Params C K R)
    (a : Num C 8 (fun s => (x s).1.val)) (v : Num C 12 (fun s => (address idx (R s) (x s)).val)) :
    Num C 16 (fun s => initPin idx (C.u s) (K s) (R s) (x s)) := by
  let i := fun s => address idx (R s) (x s)
  have c := firstSize idx (i := i) p (a.congr (fun s => by simp [i]))
  have e := prefixSize idx (i := i) p v
  refine ((((p.k.add (const C 1)).add e).add c).sub (const C 1)).congr ?_
  intro s
  unfold initPin
  dsimp only
  exact (tip_pos _ _ _ _ (by
    rw [initForms,Function.comp_apply,first_cost _ (p.bound s)]
    omega)).symm

theorem pins (p : Params C K R) (j : Num C 2 J)
    (a : Num C 8 (fun s => (x s).1.val))
    (z : Num C 6 (fun s => (idx (x s).2).val)) :
    Num C 17 (fun s => numbers idx (C.u s) (K s) (R s) (J s) (x s)) := by
  have v := (rank idx (x := x) a z).widen (show _ ≤ 12 by decide)
  have c := initial idx (x := x) p a v
  have b := p.start d (j.sub (const C 1))
  have h := ((((p.k.add (const C 1)).add b).add ((v.add (const C 1)).mul
    (const C (Flat.cost d)))).sub (const C 1))
  refine ((j.eq (const C 0)).choose c (h.widen (by decide))).congr ?_
  intro s
  cases J s <;> simp [numbers]
end FccHP.Net
