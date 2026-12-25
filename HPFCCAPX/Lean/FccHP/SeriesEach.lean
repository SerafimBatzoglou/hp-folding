module

public import FccHP.SeriesJoin

/-! A loop serializes a variable number of variable-length fields using two sums, with constant additional register depth. -/
@[expose] public section
namespace FccHP.Series
open Scan NPComplete.CookLevin
open Format (Data)
variable {S T : Type} {b c d k l m n : ℕ}

variable {C : Context S} {f : S → ℕ} {g : Index f → Data}

def each (f : S → ℕ) (g : Index f → Data) (s : S) := join fun i => g ⟨s,i⟩

theorem Word.each (p : Num C n f) (w : Word (C.child f) l b g) (hl : l+2 < 50) :
    Word C (max n l+2) (max n (max b 52)+2) (Series.each f g) := by
  constructor
  · exact (p.sum w.size).congr fun s => (Series.size (fun i => g ⟨s,i⟩)).symm
  intro i v
  have h := w.size.prior
  have off := ((v.lift f).sub h).widen (show max 50 (l+2+1) ≤ 50 by omega)
  have le := (h.le (v.lift f)).widen (show max (l+2) (max 50 1+1) ≤ 51 by omega)
  exact (p.sum ((w.atPos _ off).mul le)).congr fun s =>
    (query (fun j => g ⟨s,j⟩) (i s)).symm

abbrev Sample := (Data × Data) × ℕ

def home : Context Sample :=
  ⟨fun s => s.1.1,fun s => s.1.2,1,fun s _ => s.2⟩

theorem probe : Num home 50 (fun s => s.2) :=
  ⟨.reg 0,Nat.zero_le _,fun _ _ h => h 0 (by decide)⟩

theorem compile {F : Data × Data → Data} (w : Word home l b (fun s => F s.1))
    (hl : 6+l < 100) (hb : 9+b < 100) : Nonempty (Stream.Spec F) := by
  obtain ⟨x,p,h⟩ := w.size
  obtain ⟨y,q,r⟩ := w.atPos _ probe
  exact ⟨⟨x,y,by omega,by omega,fun u a => h ((u,a),0) (fun _ => 0) (fun _ _ => rfl),
    fun u a i _ => r ((u,a),i) (fun _ => i) (fun _ _ => rfl)⟩⟩

theorem machine {F : Data × Data → Data} (w : Word home l b (fun s => F s.1))
    (hl : 6+l < 100) (hb : 9+b < 100) :
    Nonempty (TM0ComputableInPolyTime Machine.pair id F) :=
  (compile w hl hb).map Stream.Spec.machine

end FccHP.Series
