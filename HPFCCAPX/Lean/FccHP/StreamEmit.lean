module

public import FccHP.StreamSetup

/-! The length expression is evaluated once. All free variables of the body denote the current bit position. -/
@[expose] public section
namespace FccHP.Stream
open Scan Format Machine NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i j n : ℕ} {σ τ υ : Store} {f : ℕ → ℕ} {p : Program}

def bit (z : Term) (u a : Data) (i : ℕ) := z.eval u a (fun _ => i)
def emit (z : Term) := reserve.seq ((fill (compile (fun _ => 8) 9 z)).seq (append.seq move))

theorem free (z : Term) : ScanFree (emit z) := by
  simp [emit,reserve,fill,save,append,move,get,ScanFree,scan_free]

theorem emitted (z : Term) (width_ok : 9+width z < 100)
    (h : Loaded u a s σ) (len : σ 6 = n) (size : s+s+(n+2) ≤ B)
    (bound : ∀ j < n, z.charge u a (fun _ => j) ≤ B) :
    ProgramBoundedIn B σ (emit z) ∧
      Published (n+2) (framed (bit z u a) n) ((emit z).eval σ) := by
  obtain ⟨lo,hi⟩ := room_le h
  obtain ⟨b,c,d⟩ := reserved σ
  have e := (d 6 (by decide) (by decide)).trans len
  have g := filled (f := bit z u a) (p := compile (fun _ => 8) 9 z) lo
    (show room σ + n ≤ B by omega) b e (by
      intro i v τ p
      exact Machine.correct z (input_safe h (by omega : s ≤ B) p)
        ⟨fun _ => by decide,fun _ => p.index⟩ (by decide) width_ok (bound _ v))
  have k := finished lo (show room σ+(n+2) ≤ B by omega)
    ((g.2.reg 7 (by decide)).trans c) ((g.2.reg 6 (by decide)).trans e) g.2.made
  exact ⟨⟨reserve_ok (by omega) (by omega),g.1,k.1⟩,
    by rw [emit,eval_seq,eval_seq]; exact k.2⟩

def program (x y : Term) := (calcTerm x).seq (emit y)

theorem program_free (x y : Term) : ScanFree (program x y) :=
  ⟨⟨by simp [prepare,ScanFree],scan_free _ _ _⟩,free _⟩

end FccHP.Stream
