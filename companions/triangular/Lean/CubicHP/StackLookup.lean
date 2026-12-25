module

public import CubicHP.StackRecords

/-! Total indexed access to binary tables with a separate presence bit. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial
variable {U V R : Type} {k : U → R} {x : U → Tape} {l : U → List Tape}

theorem open_record (h : Fast k x (fun u => records (l u))) :
    Fast k x (fun u => pairBits ((l u).head?.getD []) (records (l u).tail)) := by
  apply ((h.inspect Option.isSome).guard h (Fast.const k x [false])).congr
  intro u
  cases l u with
  | nil => rfl
  | cons a t => cases a <;> rfl

variable {j : U → ℕ}

theorem skip_records (h : Fast k x (fun u => records (l u))) (b : Count k x j) :
    Fast k x (fun u => records ((l u).drop (j u))) := by
  let a := fun u i => records ((l u).drop i)
  apply Fast.fold (a := a) b
  · exact h.congr fun _ => by simp [a]
  · intro r
    obtain ⟨P,e⟩ := h.size r
    exact ⟨P,fun u key i _ => (records_drop (l u) i).trans (e u key)⟩
  · have g := open_record (l := fun v : Visit j => (l v.1).drop v.2.val)
      (Advance.state k x j a)
    apply g.second.congr
    intro v
    simp only [a,List.tail_drop]

theorem Table.read (h : Table k x l) (b : Count k x j) :
    Fast k x (fun u => (l u)[j u]?.getD []) := by
  apply (open_record (l := fun u => (l u).drop (j u)) (skip_records h.data b)).first.congr
  intro u
  simp [List.head?_drop]

theorem Table.query (h : Table k x l) (b : Count k x j) :
    Fast k x (fun u => decide (j u < (l u).length) :: (l u)[j u]?.getD []) := by
  apply (b.succ.le h.len).cons (h.read b)

end CubicHP.Machine.Stack
