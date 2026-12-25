module

public import CubicHP.Forced

/-! Invert the compiler for a covalent HH dimer. Use the preceding P
    as its address, so a terminal pair inside HHH never qualifies. -/
@[expose] public section
namespace CubicHP.Spell
open Letter

variable {w v : Word} {a : ℕ} {g m : ℕ}

def Twin (w : Word) (a : ℕ) :=
  ¬ Hot w a ∧ Hot w (a+1) ∧ Hot w (a+2) ∧ ¬ Hot w (a+3)

theorem twin_drop (w : Word) (a k : ℕ) : Twin w (a+k) ↔ Twin (w.drop a) k := by
  simp only [Twin,hot_drop,Nat.add_assoc]

theorem twin_of_bond {i j : Idx w} (s : Syntax w)
    (u : Terminal i) (v : Terminal j) (eq : i.val+1 = j.val) :
    ∃ a, i.val = a+1 ∧ Twin w a := by
  obtain ⟨l,_,li,_⟩ := s.capped.neighbors u.1
  obtain ⟨_,r,_,jr⟩ := s.capped.neighbors v.1
  refine ⟨l.val,li.symm,?_,?_,?_,?_⟩
  · rw [hot_val]
    intro hl
    have e := u.unique_H (.inr li) (.inl eq) hl v.1
    subst l
    omega
  · rw [li,hot_val]
    exact u.1
  · rw [show l.val+2 = j.val by omega,hot_val]
    exact v.1
  · rw [show l.val+3 = r.val by omega,hot_val]
    intro hr
    have e := v.unique_H (.inr eq) (.inl jr) u.1 hr
    subst r
    omega

theorem twin_dimers (q : ℕ) (cold : ¬ Hot v 0) (h : Twin (dimers q v) a) :
    (∃ d < q, a = 5*d) ∨ ∃ k, a = 5*q+k ∧ Twin v k := by
  induction q generalizing a with
  | zero => exact .inr ⟨a,by omega,h⟩
  | succ q ih =>
    by_cases low : 5 ≤ a
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le low
      rw [twin_drop] at h
      rcases ih (a := k) h with ⟨d,le,e⟩|⟨j,e,p⟩
      · exact .inl ⟨d+1,by omega,by omega⟩
      · exact .inr ⟨j,by omega,p⟩
    have cases5 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases cases5 with rfl|rfl|rfl|rfl|rfl
    · exact .inl ⟨0,by omega,rfl⟩
    · simp [Twin,dimers] at h
    · simp [Twin,dimers] at h
    · simp [Twin,dimers] at h
    · simp [Twin,dimers] at h
      cases q <;> simp [dimers,cold] at h

theorem twin_through (ds : List ℕ)
    (h : Twin (through ds (P::H::H::H::v)) a) :
    (∃ l q r d, ds = l ++ q::r ∧ d < q ∧ a = span l+6+5*d) ∨
    ∃ k, a = span ds+4+k ∧ Twin v k := by
  induction ds generalizing a with
  | nil =>
    by_cases lo : 4 ≤ a
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
      rw [twin_drop] at h
      exact .inr ⟨k,rfl,h⟩
    have small : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases small with rfl|rfl|rfl|rfl <;> simp [Twin,through] at h
  | cons q ds ih =>
    have lo : 6 ≤ a := by
      by_contra bad
      have z : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
      rcases z with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Twin,through] at h
      cases q with
      | zero => cases ds <;> simp [dimers,through] at h
      | succ q => simp [dimers] at h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [twin_drop] at h
    change Twin (dimers q (through ds (P::H::H::H::v))) k at h
    rcases twin_dimers _ (by cases ds <;> simp [through]) h with ⟨d,le,e⟩|⟨j,e,p⟩
    · exact .inl ⟨[],q,ds,d,rfl,le,by rw [e]; rfl⟩
    rcases ih p with ⟨l,x,r,d,rfl,le,b⟩|⟨u,b,t⟩
    · refine .inl ⟨q::l,x,r,d,rfl,le,?_⟩
      change 6+k = 6+5*q+span l+6+5*d
      omega
    · refine .inr ⟨u,?_,t⟩
      change 6+k = 6+5*q+span ds+4+u
      omega

theorem twin_pads (n : ℕ) (cold : ¬ Hot v 0) (h : Twin (List.replicate n P ++ v) a) :
    ∃ k, a = n+k ∧ Twin v k := by
  induction n generalizing a with
  | zero => exact ⟨a,by omega,h⟩
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append] at h
    cases a with
    | zero => cases n <;> simp [Twin,List.replicate_succ,cold] at h
    | succ a =>
      obtain ⟨k,e,p⟩ := ih (a := a) (by simpa [Twin] using h)
      exact ⟨k,by omega,p⟩

theorem locate_twin_emit (s : Strand) (ss : List Strand) (h : Twin (emit g m s ss) a) :
    ∃ e : Event g m (s::ss), ∃ d < e.q, a = e.base+6+5*d := by
  induction ss generalizing s a with
  | nil =>
    rw [emit] at h
    rcases twin_through (v := [P]) _ h with ⟨l,q,r,d,eq,le,b⟩|⟨k,_,t⟩
    · exact ⟨⟨[],s,[],l,q,r,rfl,eq⟩,d,le,by simpa [Event.base,offset]⟩
    · have lt := index_of_hot t.2.1
      change k+1 < 1 at lt
      omega
  | cons t ts ih =>
    rw [emit] at h
    rcases twin_through _ h with ⟨l,q,r,d,eq,le,b⟩|⟨k,b,p⟩
    · exact ⟨⟨[],s,t::ts,l,q,r,rfl,eq⟩,d,le,by simpa [Event.base,offset]⟩
    · let n := steps g m s t - 4
      change Twin (List.replicate (n+2) P ++ emit g m t ts) k at p
      obtain ⟨j,d,z⟩ := twin_pads _ (emit_syntax ..).first p
      obtain ⟨e,x,le,c⟩ := ih t z
      have head : e.pre.headD e.s = t := by
        have general (l : List Strand) (s : Strand) (r : List Strand) (y : t::ts = l ++ s::r) :
            l.headD s = t := by cases l <;> simp at y ⊢ <;> exact y.1.symm
        exact general _ _ _ e.strand
      refine ⟨⟨s::e.pre,e.s,e.post,e.l,e.q,e.r,by rw [List.cons_append,← e.strand],e.gates⟩,
        x,le,?_⟩
      change a = offset g m (s::e.pre) e.s + span e.l + 6+5*x
      rw [offset,head]
      unfold Event.base at c
      have low : 4 ≤ steps g m s t := by unfold steps; omega
      unfold n at d
      omega

theorem locate_twin {ss : List Strand} (h : Twin (word g m ss) a) :
    ∃ e : Event g m ss, ∃ d < e.q, a = e.base+6+5*d := by
  cases ss with
  | nil =>
    have lt := index_of_hot h.2.1
    change a+1 < 1 at lt
    omega
  | cons s ss => exact locate_twin_emit s ss h

end CubicHP.Spell
