module

public import FccHP.NetSymbol

/-! An OR over all remaining candidate bits tests position against the last delimiter even for invalid candidates. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {K R J N : S → ℕ} (idx : Cell D ≃ Fin d)

theorem presentCols (k : Num C 2 K) (n : Num C 16 N) (j : Num C 5 J) :
    Columns C 22 57 (fun s => block (K s+1) Fin.val (N s) (present (K s) (J s))) := by
  let M := fun s => K s+1
  have v := index C M
  have w := (j.lift M).lt v
  have b := gate (op := fun z : Index M => fun u _ => decide (J z.1 < z.2.val) && u)
    (v.widen (by decide : 0 ≤ 5)) (v.widen (by decide))
    (fun u _ => by
      cases u
      · exact ((const _ 0).widen (by decide : 0 ≤ 5)).congr (fun _ => by simp)
      refine w.congr ?_
      intro s
      by_cases e : J s.1 < s.2.val <;> simp [flag,e]) (by decide) (by decide)
  have t := (k.add (const C 1)).widen (by decide : _ ≤ 16)
  unfold present
  refine choices (k := fun _ => 1) (l := 5) (d := 53)
    (fun _ => Equiv.refl _) _ _ (fun _ _ => rfl) (fun _ => by decide)
    t n ((const C 1).widen (by decide)) t
    (by decide) (by decide) ?_ (by decide)
  exact b

theorem presentTip (k : Num C 2 K) (n : Num C 16 N) (J : S → ℕ) :
    Num C 17 (fun s => tip (K s+1) (N s) Fin.val (present (K s) (J s))) := by
  have w := (((k.add (const C 1)).add n).add (extraSize k)).sub (const C 1)
  refine w.congr ?_
  intro s
  have e : (present (K s) (J s)).cost = extra (K s) :=
    existsCost _ _ (fun _ => rfl)
  rw [tip_pos _ _ _ _ (by rw [e,extra]; omega),e]
end FccHP.Net
