module

public import FccHP.PacketRecord

/-! Divide a word interval into indexed substrings. Only centers
must be covered, so all-P separators may lie in the gaps. -/
@[expose] public section
namespace FccHP
variable {w : Word} {o e a b c d n m q k M : ℕ} {L : Alphabet q k M}
  {I J : Type} {x : Idx w}

/-- Left endpoint of each printed item, skipping d letters between items. -/
def offsets (d : ℕ) : {n : ℕ} → ℕ → (Fin n → Word) → Fin n → ℕ
  | 0, _, _, i => i.elim0
  | _+1, start, parts, i => Fin.cases start
      (offsets d (start+(parts 0).length+d) (fun j => parts j.succ)) i

structure Divide (w : Word) (o e : ℕ) (parts : I → Word) (off : I → ℕ) : Prop where
  enclosed : ∀ i, Enclosed w (off i) (parts i)
  low : ∀ i, o ≤ off i
  high : ∀ i, off i + (parts i).length ≤ e
  sep : ∀ i j, i ≠ j → off i+(parts i).length ≤ off j ∨ off j+(parts j).length ≤ off i
  cover : ∀ x : Idx w, o ≤ x.val → x.val < e → Center x →
    ∃ i, off i ≤ x.val ∧ x.val < off i+(parts i).length

theorem Divide.empty (parts : Fin 0 → Word) (o : ℕ) (w : Word) :
    Divide w o o parts (offsets d o parts) := by
  refine ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
    fun i => i.elim0,?_⟩
  intro x lo hi
  omega

theorem Divide.cons {parts : Fin (n+1) → Word} {off : Fin n → ℕ}
    (first : Enclosed w o (parts 0))
    (space : o+(parts 0).length ≤ a) (top : a ≤ e)
    (blank : ∀ x : Idx w, o+(parts 0).length ≤ x.val → x.val < a → ¬Center x)
    (rest : Divide w a e (fun i => parts i.succ) off) :
    Divide w o e parts (Fin.cases o off) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact first
    | succ i => exact rest.enclosed i
  · intro i
    cases i using Fin.cases with
    | zero => exact le_rfl
    | succ i => exact le_trans (by omega : o ≤ a) (rest.low i)
  · intro i
    cases i using Fin.cases with
    | zero => exact space.trans top
    | succ i => exact rest.high i
  · intro i j ne
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ j => exact .inl (space.trans (rest.low j))
    | succ i =>
      cases j using Fin.cases with
      | zero => exact .inr (space.trans (rest.low i))
      | succ j => exact rest.sep i j (fun h => ne (congrArg Fin.succ h))
  · intro x lo hi mid
    by_cases left : x.val < o+(parts 0).length
    · exact ⟨0,lo,left⟩
    have low : a ≤ x.val := by
      by_contra h
      exact blank x (by omega) (by omega) mid
    obtain ⟨i,h⟩ := rest.cover x low hi mid
    exact ⟨i.succ,h⟩

end FccHP
