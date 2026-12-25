module

public import FccHP.SourceChoice

/-! A constant-size lookup for each cell and target label, with shared head and neighbor wires. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

abbrev Pins (D : Device) (r : ℕ) := Axis r × Cell D

variable {D : Device} {r d : ℕ}

def litRow (v : Row D r) (x : Pins D r) := decide (v x.1 = x.2)

def tracksBits (b : Bus t (Pins D r)) (w : Bits t) (v : Row D r) :=
  b.read w = litRow v

def table (idx : Cell D ≃ Fin d) (out : Pins D r) : Form (Pins D r) :=
  Form.someOf idx fun h =>
    Form.someOf idx fun y =>
      .bin (fun p q => p && q &&
        decide (localRule D (decide (offset r out.1 = 0)) h y = out.2))
        (.leaf (loc r 0,h)) (.leaf (loc r (offset r out.1 + shift D h),y))

theorem table_size (idx : Cell D ≃ Fin d) (out : Pins D r) :
    (table idx out).cost ≤ 1+d*((1+d*(1+1))+1) := by
  apply Form.some_size
  intro h
  apply Form.some_size
  intro y
  exact le_rfl

theorem table_eq (idx : Cell D ≃ Fin d) (v : Row D r) (out : Pins D r) :
    (table idx out).value (litRow v) = litRow (advance D r v) out := by
  apply Bool.eq_iff_iff.mpr
  simp only [table,Form.some_spec,Form.value,litRow,advance,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,y,⟨rfl,rfl⟩,e⟩
    exact decide_eq_true e
  intro e
  exact ⟨_,_,⟨rfl,rfl⟩,of_decide_eq_true e⟩

def address (idx : Cell D ≃ Fin d) (r : ℕ) : Pins D r ≃ Fin ((r+r+1)*d) :=
  ((Equiv.refl _).prodCongr idx).trans finProdFinEquiv

def stepBus (idx : Cell D ≃ Fin d) (b : Bus t (Pins D r)) :=
  b.layer (address idx r) (table idx)

theorem step_eq (idx : Cell D ≃ Fin d) {v : Row D r} {b : Bus t (Pins D r)} {w : Bits t}
    (h : tracksBits b w v) : tracksBits (stepBus idx b) w (advance D r v) := by
  funext y
  rw [stepBus,Bus.layer_eq,show b.read w = _ from h,table_eq]

end FccHP.Source
