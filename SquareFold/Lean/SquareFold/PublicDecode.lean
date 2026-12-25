module

public import SquareFold.PublicStatement

/-! Directly read the machine's bits, without any library walk decoder.
A legal instruction stream determines every site of the returned walk. -/
@[expose] public section
namespace SquareFold.Public
variable {n : ℕ} {p q : Fin n → ℤ × ℤ}

def parse : List Bool → Option (List (ℤ × ℤ))
  | [] => some []
  | false :: axis :: neg :: tail => do
    let ds ← parse tail
    let d : ℤ := if neg then -1 else 1
    return (if axis then (0,d) else (d,0)) :: ds
  | _ => none

def position (out : List Bool) (i : Fin n) : ℤ × ℤ :=
  (((parse out).getD []).take i.val).sum

theorem decode_steps (l : List (ℤ × ℤ))
    (h : ∀ d ∈ l, d.1.natAbs + d.2.natAbs = 1) :
    parse (l.flatMap code) = some l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have t := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    obtain ⟨x,y⟩ := d
    have u := h (x,y) (by simp)
    change x.natAbs + y.natAbs = 1 at u
    have f : x = 0 ∧ y = 1 ∨ x = 0 ∧ y = -1 ∨ x = 1 ∧ y = 0 ∨ x = -1 ∧ y = 0 := by
      omega
    rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [code,parse,t]

theorem read_steps (h : walk p) : parse (instructions p) = some (differences p) := by
  apply decode_steps
  intro d hd
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
  have a := h.2 ⟨i.val, by omega⟩ ⟨i.val+1,by omega⟩ rfl
  simp only [Prod.fst_sub,Prod.snd_sub,adjacent] at a ⊢
  omega

theorem reconstruct (h : walk p) (zero : ∀ i, i.val = 0 → p i = (0,0)) :
    position (instructions p) = p := by
  funext i
  unfold position
  rw [read_steps h,Option.getD_some]
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact (zero ⟨0,hi⟩ rfl).symm
  | succ i ih =>
    change ((differences p).take (i+1)).sum = _
    have len : i < (differences p).length := by simp [differences]; omega
    rw [← List.take_append_getElem len,List.sum_append,List.sum_singleton]
    have eq := ih (by omega)
    change ((differences p).take i).sum = p ⟨i,_⟩ at eq
    rw [eq]
    simp only [differences,List.getElem_ofFn]
    abel

theorem unique (h : walk p) (z : ∀ i, i.val = 0 → p i = (0,0))
    (g : walk q) (w : ∀ i, i.val = 0 → q i = (0,0))
    (same : instructions p = instructions q) : p = q :=
  (reconstruct h z).symm.trans ((congrArg (position (n := n)) same).trans (reconstruct g w))

theorem actual {s : Fin n → Bool} {out : List Bool} (r : result s out) :
    (parse out).isSome ∧ walk (position (n := n) out) ∧
      ∀ q, walk q → (69*score s q+199)/200 ≤ score s (position out) := by
  obtain ⟨p,h,z,rfl,_,best,_,limit,ratio⟩ := r
  rw [read_steps h,reconstruct h z]
  refine ⟨rfl,h,?_⟩
  intro q g
  have := limit q g
  omega

open NPComplete.CookLevin in
theorem decoded_guarantee (h : Theorem) :
    ∃ f : List Bool → List Bool,
      Nonempty (TM0ComputableInPolyTime id id f) ∧
      ∀ s, (parse (f s)).isSome ∧ walk (position (n := s.length) (f s)) ∧
        ∀ q, walk q → (69*score s.get q+199)/200 ≤ score s.get (position (f s)) := by
  obtain ⟨f,clock,good⟩ := h
  exact ⟨f,clock,fun s => actual (good s)⟩

end SquareFold.Public
