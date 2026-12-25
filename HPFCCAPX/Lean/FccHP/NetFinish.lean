module

public import FccHP.NetAny

/-! Uniform column producers for the false literal and the full OR chain, with explicit register bounds. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {t n k m : S → ℕ}

theorem repeatGate {F : Index m → Node} (p : Num C b m)
    (w : Columns (C.child m) l d (fun x => [F x])) (h : l+2 < 50) :
    Columns C (max b l+2) (max b (max d 52)+2)
      (fun s => List.ofFn fun i => F ⟨s,i⟩) := by
  apply (Columns.each p w h).congr
  intro s
  rw [group,List.ofFn_eq_map,List.ofFn_eq_map]
  generalize List.finRange (m s) = z
  induction z <;> simp [*]

theorem chain_cols (pt : Num C b t) (pn : Num C b n) (pk : Num C b k) (pm : Num C b m)
    (lo : 1 ≤ b) (hi : b+4 < 50) :
    Columns C (b+4) 55 (fun s => chain (t s) (n s) (k s) (m s)) := by
  let j := index C m
  let q := (pt.add pn).lift m
  have l := (q.add (((pm.lift m).sub j).mul (pk.lift m))).sub (const _ 1)
  have r := (q.add ((pm.mul pk).lift m)).add j
  have a := simple (l.widen (by omega : _ ≤ b+2)) (r.widen (by omega : _ ≤ b+2))
    (· || ·) (by omega) (by omega)
  have z := repeatGate (F := fun s => combine (t s.1) (n s.1) (k s.1) (m s.1) s.2.val)
    pm a (by omega)
  exact z.widen (by omega) (by omega)

theorem finish_cols (pt : Num C b t) (pn : Num C b n) (pk : Num C b k) (pm : Num C b m)
    (lo : 1 ≤ b) (hi : b+4 < 50) :
    Columns C (b+5) 56 (fun s => finish (t s) (n s) (k s) (m s)) := by
  have p := (pt.widen (by omega : b ≤ b+2)).prev
    ((pn.add (pm.mul pk)).widen (by omega : _ ≤ b+2))
  have g := simple p p (fun _ _ => false) (by omega) hi
  exact (g.append (chain_cols pt pn pk pm lo hi) hi).widen (by omega) (by decide)

end FccHP.Net
