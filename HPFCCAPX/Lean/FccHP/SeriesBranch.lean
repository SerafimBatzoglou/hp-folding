module

public import FccHP.NetLookup

/-! A test may guard a calculation on a restricted input domain. Both branch terms remain total. -/
@[expose] public section
namespace FccHP.Series
open Scan NPComplete.CookLevin
open Format (Data)
variable {S T : Type} {b c d k l m n : ℕ}

variable {C : Context S} {H : S → Prop} [DecidablePred H] {f : S → ℕ}

def Context.take (C : Context S) (H : S → Prop) : Context {s // H s} :=
  ⟨fun x => C.u x.val,fun x => C.a x.val,C.depth,fun x => C.slots x.val⟩

theorem Num.take (p : Num C b f) (H : S → Prop) :
    Num (C.take H) b (fun x => f x.val) := by
  obtain ⟨z,h,e⟩ := p
  exact ⟨z,h,fun x v l => e _ _ l⟩

theorem Num.branch (p : Num C n (fun s => flag (H s)))
    (q : Num (C.take H) b (fun x => f x.val))
    (r : Num (C.take (fun s => ¬H s)) b (fun x => f x.val)) :
    Num C (max b (n+2)+1) f := by
  obtain ⟨z,h,e⟩ := p
  obtain ⟨y,j,a⟩ := q
  obtain ⟨x,k,g⟩ := r
  refine ⟨.op .add (.op .mul y z) (.op .mul x (.op .sub (.num 1) z)),?_,?_⟩
  · simp only [Machine.width]; omega
  intro s v u
  simp only [Term.eval,Op.apply,e _ _ u]
  by_cases yes : H s
  · have b := a ⟨s,yes⟩ v u
    simp only [Context.take] at b
    simp [flag,yes,b]
  have b := g ⟨s,yes⟩ v u
  simp only [Context.take] at b
  simp [flag,yes,b]

theorem Num.choose {g : S → ℕ} (p : Num C n (fun s => flag (H s)))
    (q : Num C b f) (r : Num C b g) :
    Num C (max b (n+2)+1) (fun s => if H s then f s else g s) :=
  branch p ((q.take H).congr fun x => (ite_eq_left x.property).symm)
    ((r.take (fun s => ¬ H s)).congr fun x => (ite_eq_right x.property).symm)

theorem Columns.branch {w : S → List Flat.Node} (p : Num C n (fun s => flag (H s)))
    (q : Columns (C.take H) l b (fun x => w x.val))
    (r : Columns (C.take (fun s => ¬H s)) l b (fun x => w x.val)) :
    Columns C (max l (n+2)+1) (max b (n+2)+1) w :=
  fun i => ⟨Num.branch p (q i).size (r i).size,fun _ h =>
    Num.branch p ((q i).atPos _ (h.take _)) ((r i).atPos _ (h.take _))⟩

end FccHP.Series
