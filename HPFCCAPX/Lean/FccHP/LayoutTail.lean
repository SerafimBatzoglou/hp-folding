module

public import FccHP.LayoutHeadMachine

/-! Serialize the padded baseline at the end of the circuit body. -/
@[expose] public section
namespace FccHP.Layout
open Source Verifier Protect NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

open Scan

def padded (p : Polynomial ℕ) (x : Data × Data) :=
  List.ofFn (Source.pad (p.eval x.1.length) x.2)

def addMarker : Term :=
  .op .either (.bit true (.reg 0)) (.op .eq (.reg 0) (.len true))

theorem marker (u a : Data) (k i : ℕ) (h : i < k+1) :
    Stream.bit addMarker u a i = cell (List.ofFn (Source.pad k a)) i := by
  simp only [Stream.bit,addMarker,Term.eval,↓reduceIte]
  rw [Op.apply,Op.apply]
  simp only [Scan.cell,List.getElem?_ofFn,h,↓reduceDIte,Option.getD_some,Source.pad]
  by_cases e : i = a.length
  · simp [e,flag]
  simp only [flag,ite_eq_right e]
  cases p : (a[i]?).getD false <;> simp

theorem padded_spec (p : Polynomial ℕ) : Nonempty (Stream.Spec (padded p)) := by
  obtain ⟨l,hl,el⟩ := numeric false (p+1)
  refine ⟨⟨l,addMarker,by omega,by decide,?_,?_⟩⟩
  · intro u a; simp [Machine.answer,el,padded]
  intro u a i h
  simp only [padded,List.length_ofFn] at h
  exact marker u a _ i h

theorem row_bits (k : ℕ) (w : Protect.Bits k) :
    (Format.rows Format.bit k).write w = List.ofFn w := by
  induction k with
  | zero => simp [Format.rows,Format.empty]
  | succ k ih =>
    change w 0 :: (Format.rows Format.bit k).write (fun i => w i.succ) = _
    rw [ih,List.ofFn_succ]

variable {P : Source.Problem} (A : Algorithm P)

theorem suffix (u : Data) :
    (Format.rows Format.bit (A.input u).t).write (A.input u).baseline =
      padded A.length (u,A.solve u) := by
  rw [row_bits]
  rfl

theorem pad_machine (p : Polynomial ℕ) :
    Nonempty (TM0ComputableInPolyTime Machine.pair id (padded p)) :=
  (padded_spec p).map (fun z => z.machine)

end FccHP.Layout
