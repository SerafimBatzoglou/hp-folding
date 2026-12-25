module

public import CubicHP.StackThresholds

/-! Take a prefix of a binary output, with truncation beyond its end. -/
@[expose] public section
namespace CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x y : U → Tape} {n : U → ℕ}

theorem Fast.take (h : Fast k x y) (b : Count k x n) :
    Fast k x (fun u => (y u).take (n u)) := by
  let a := fun u i => (y u).take i
  apply Fast.fold (a := a) b
  · exact Fast.const k x []
  · intro r
    obtain ⟨P,e⟩ := h.size r
    refine ⟨P,fun u key i _ => ?_⟩
    apply le_trans _ (e u key)
    simp [a]
  · have read := (h.atStep (s := a) n).discard (Advance.index k x n a)
    have next := (read.inspect Option.isSome).guard
      (read.inspect (fun o => o.getD false)) (Fast.const _ _ [])
    apply ((Advance.state k x n a).append next).congr
    intro v
    dsimp only [a]
    rw [List.take_add_one,List.head?_drop]
    cases (y v.1)[v.2.val]? <;> rfl

def offsetFound (s : Tape) := Nat.findGreatest (fun j => s[s.length-j]?.getD false = true) s.length

theorem Fast.offsetFound (h : Fast k x y) :
    Count k x (fun u => Stack.offsetFound (y u)) := by
  have n := Count.len h
  apply n.greatest
  have r := Fast.refl (tag k (fun u => (y u).length)) (seek x (fun u => (y u).length))
  have b := (n.onSeek (fun u => (y u).length)).sub (Count.index _ _ _)
  apply (((r.first.trans (h.pull Sigma.fst)).discard b).inspect (fun a => a.getD false)).congr
  intro v
  simp [List.head?_drop]

end CubicHP.Machine.Stack
