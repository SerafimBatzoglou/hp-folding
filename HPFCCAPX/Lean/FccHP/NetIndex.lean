module

public import FccHP.SeriesDivide

/-! Resolve a row number into its tape position and finite label. Encode the reverse operation with a multiply and an add. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable (idx : Cell D ≃ Fin d) {R : S → ℕ} {x : ∀ s, Pins D (R s)}

theorem positive (idx : Cell D ≃ Fin d) : 0 < d :=
  Nat.zero_lt_of_lt (idx (initState D, none)).isLt

theorem axis {j : ∀ s, Fin ((R s+R s+1)*d)}
    (p : Num C b (fun s => (j s).val)) :
    Num C (max b 1+3) (fun s => ((address idx (R s)).symm (j s)).1.val) :=
  p.divConst (positive idx)

theorem label {j : ∀ s, Fin ((R s+R s+1)*d)}
    (p : Num C b (fun s => (j s).val)) :
    Num C (max b 1+4) (fun s => (idx ((address idx (R s)).symm (j s)).2).val) := by
  refine (p.modConst (positive idx)).congr ?_
  intro s
  simp [address]

theorem rank (a : Num C b (fun s => (x s).1.val))
    (p : Num C l (fun s => (idx (x s).2).val)) :
    Num C (max l (max 1 (b+1)+1)) (fun s => (address idx (R s) (x s)).val) := by
  have v := p.add ((const C d).mul a)
  exact v.widen (by omega)

variable {K : S → ℕ}

structure Params (C : Context S) (K R : S → ℕ) : Prop where
  k : Num C 2 K
  r : Num C 2 R
  bound : ∀ s, limit (C.u s) (K s) ≤ R s

theorem Params.lift (p : Params C K R) (N : S → ℕ) :
    Params (C.child N) (fun x => K x.1) (fun x => R x.1) :=
  ⟨p.k.lift N,p.r.lift N,fun _ => p.bound _⟩

theorem Params.take (p : Params C K R) (H : S → Prop) :
    Params (C.take H) (fun x => K x.val) (fun x => R x.val) :=
  ⟨p.k.take H,p.r.take H,fun _ => p.bound _⟩
end FccHP.Net
