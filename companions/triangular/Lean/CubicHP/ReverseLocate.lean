module

public import CubicHP.Parity

/-! Recover the program occurrence of any three consecutive H letters.
    Neither strand spellings nor gate lists have to be distinct. -/
@[expose] public section
namespace CubicHP.Spell
open Letter

def Run3 (w : Word) (a : ℕ) := Hot w a ∧ Hot w (a+1) ∧ Hot w (a+2)

variable {w v : Word} {a : ℕ} {g m : ℕ}

theorem Run3.of_middle (s : Syntax w) {i : Idx w} (h : Middle i) :
    ∃ a, i.val = a+1 ∧ Run3 w a := by
  obtain ⟨l,r,li,ir⟩ := s.capped.neighbors h.1
  refine ⟨l.val,li.symm,(hot_val _).mpr (h.2 l (.inr li)),?_,?_⟩
  · rw [li,hot_val]
    exact h.1
  · rw [show l.val+2 = r.val by omega,hot_val]
    exact h.2 r (.inl ir)

theorem run3_drop (w : Word) (a b : ℕ) : Run3 w (a+b) ↔ Run3 (w.drop a) b := by
  simp only [Run3,hot_drop,Nat.add_assoc]

theorem run3_dimer (d : ℕ) (h : Run3 (dimers d v) a) :
    ∃ k, a = 5*d+k ∧ Run3 v k := by
  induction d generalizing a with
  | zero => exact ⟨a,by omega,h⟩
  | succ d ih =>
    have le : 5 ≤ a := by
      by_contra bad
      have z : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
      rcases z with rfl|rfl|rfl|rfl|rfl <;> simp [Run3,dimers] at h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [run3_drop] at h
    obtain ⟨j,e,p⟩ := ih (a := k) h
    exact ⟨j,by omega,p⟩

theorem run3_through (ds : List ℕ) (cold : ¬ Hot v 0)
    (h : Run3 (through ds (P::H::H::H::v)) a) :
    (∃ l r, ds = l ++ r ∧ a = span l + 1) ∨
    ∃ k, a = span ds + 4 + k ∧ Run3 v k := by
  induction ds generalizing a with
  | nil =>
    by_cases le : 4 ≤ a
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
      rw [run3_drop] at h
      exact .inr ⟨k,rfl,h⟩
    have z : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases z with rfl|rfl|rfl|rfl
    · simp [Run3,through] at h
    · exact .inl ⟨[],[],rfl,rfl⟩
    · simp [Run3,through,cold] at h
    · simp [Run3,through,cold] at h
  | cons q ds ih =>
    by_cases le : 6 ≤ a
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
      rw [run3_drop] at h
      change Run3 (dimers q (through ds (P::H::H::H::v))) k at h
      obtain ⟨j,e,p⟩ := run3_dimer _ h
      rcases ih p with ⟨l,r,rfl,b⟩|⟨u,b,t⟩
      · refine .inl ⟨q::l,r,rfl,?_⟩
        change 6+k = 6+5*q+span l+1
        omega
      · refine .inr ⟨u,?_,t⟩
        change 6+k = 6+5*q+span ds+4+u
        omega
    have z : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
    rcases z with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Run3,through] at h
    exact .inl ⟨[],_,rfl,rfl⟩

theorem run3_pads (n : ℕ) (h : Run3 (List.replicate n P ++ v) a) :
    ∃ k, a = n+k ∧ Run3 v k := by
  induction n generalizing a with
  | zero => exact ⟨a,by omega,h⟩
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append] at h
    cases a with
    | zero => simp [Run3] at h
    | succ a =>
      obtain ⟨k,e,p⟩ := ih (a := a) (by simpa [Run3] using h)
      exact ⟨k,by omega,p⟩

/-- Address of a triple middle, by an occurrence of a strand and the
    gates already read inside it. -/
structure Address (g m : ℕ) (ss : List Strand) (b : ℕ)
    (pre : List Strand) (s : Strand) (post : List Strand) (l r : List ℕ) : Prop where
  strand : ss = pre ++ s::post
  gates : s.gates = l ++ r
  index : b = offset g m pre s + span l + 2

theorem locate_emit (s : Strand) (ss : List Strand) (h : Run3 (emit g m s ss) a) :
    ∃ pre u post l r, Address g m (s::ss) (a+1) pre u post l r := by
  induction ss generalizing s a with
  | nil =>
    rw [emit] at h
    rcases run3_through (v := [P]) _ (by simp) h with ⟨l,r,e,b⟩|⟨k,_,t⟩
    · exact ⟨[],s,[],l,r,rfl,e,by rw [offset,zero_add,b]⟩
    · have lt := index_of_hot t.2.2
      change k+2 < 1 at lt
      omega
  | cons t ts ih =>
    rw [emit] at h
    rcases run3_through _ (by simp) h with ⟨l,r,e,b⟩|⟨k,b,p⟩
    · exact ⟨[],s,t::ts,l,r,rfl,e,by rw [offset,zero_add,b]⟩
    · have le : 2 ≤ k := by
        by_contra bad
        have z : k = 0 ∨ k = 1 := by omega
        rcases z with rfl|rfl <;> simp [Run3] at p
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
      rw [run3_drop] at p
      change Run3 (List.replicate (steps g m s t-4) P ++ emit g m t ts) j at p
      obtain ⟨k,d,z⟩ := run3_pads _ p
      obtain ⟨pre,u,post,l,r,e,c,i⟩ := ih t z
      have hd : pre.headD u = t := by
        cases pre <;> simp at e ⊢ <;> exact e.1.symm
      refine ⟨s::pre,u,post,l,r,by rw [List.cons_append,e],c,?_⟩
      have low : 4 ≤ steps g m s t := by unfold steps; omega
      rw [offset,hd]
      omega

theorem locate_middle {ss : List Strand} {i : Idx (word g m ss)} (h : Middle i) :
    ∃ pre s post l r, Address g m ss i.val pre s post l r := by
  obtain ⟨a,e,u⟩ := Run3.of_middle (syntax_word ..) h
  rw [e]
  cases ss with
  | nil =>
    have lt := index_of_hot u.2.2
    change a+2 < 1 at lt
    omega
  | cons s ss => exact locate_emit s ss u

end CubicHP.Spell
