module

public import SquareFold.PriorPairs

/-! At a switch with incoming distance one, the center is plain
immediately after a flag. The original discount applies, and the
restricted S93 rule cannot restore this center. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

theorem zero_blocked {R : ReadingZ} {x : ℤ} {p : Ending ℤ}
    (a : Unique R) (i : Cell.plain x (some p) ∈ R.cells) (f : p.run.flag)
    (S T : Finset ℤ) (U : ReadingZ) (y : ℤ) : award S T R U x y = 0 := by
  rw [← now R] at i
  obtain ⟨⟨c,b⟩,m,e⟩ := List.mem_map.mp i
  change c = _ at e
  subst c
  rw [award,lookup_key (z := x) a.x m rfl]
  cases byKey keyY y (windows U) with
  | none => rfl
  | some t =>
    have k : ¬ eligible S (.plain x (some p)) := by
      simp [eligible,blocked,Cell.prior,zeroOpt,bit,f]
    simp [opt,prize,early,k]

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {k : ℕ} {u rev : Bool} {x y : Offer} {z v : ℤ}

theorem local_discount {a b c t : Tab}
    (i : c ∈ (reading d h false).cells) (j : t ∈ (reading d h true).cells)
    (l : Link a c) (r : Link b t)
    (p : marker rev u (a,b) = .inr z) (q : marker rev u (c,t) = .inl (z+1))
    (o : marker (!rev) u (c,t) = .inr v)
    (g : emitAt d h u (c,t) = some y) :
    rule d h y = 0 ∧ (y.singleton → y.charge ≤ 2) := by
  cases rev with
  | false =>
    have m : route (!u) t.slot c.slot = .inr v := o
    obtain ⟨e,f,b1,b2⟩ := discount_flag (d := chosen_disjoint d false)
      (h := chosen_more h false) (rev := false) (u := u) (x := z) i l r p q (routed_pos j m)
    subst c
    cases t with
    | plain _ _ => contradiction
    | marked w y idx =>
      change win u e.run.singles.length (idx-1) = 0 at b2
      simp only [emitAt,emit,Option.some.injEq] at g
      subst_vars
      simp only [rule,lookupRule,Bool.false_eq_true,↓reduceIte]
      refine ⟨zero_blocked (unique_reading d h false) i b1
        (X false A) (X true A) (reading d h true) y,?_⟩
      intro s
      simp [opt,tax,lost,face,s,b1,b2]
  | true =>
    have m : route u c.slot t.slot = .inr v := o
    obtain ⟨e,f,b1,b2⟩ := discount_flag (d := chosen_disjoint d true)
      (h := chosen_more h true) (rev := true) (u := !u) (x := z) j r l p q (routed_pos i m)
    subst t
    cases c with
    | plain _ _ => contradiction
    | marked w y idx =>
      change win (!u) e.run.singles.length (idx-1) = 0 at b2
      simp only [emitAt,emit,Option.some.injEq] at g
      subst_vars
      simp only [rule,lookupRule,Bool.false_eq_true,↓reduceIte]
      refine ⟨zero_blocked (unique_reading d h true) j b1
        (X true A) (X false A) (reading d h false) y,?_⟩
      intro s
      simp [opt,tax,lost,face,s,b1,b2]

theorem plan_discount (i : x ∈ plan d h u k) (j : y ∈ plan d h u k)
    (e : x.centerLeft ≠ y.centerLeft) (a : y.insertion = false) (b : x.insertion = false)
    (t : y.center = x.tip+1) : rule d h y = 0 ∧ (y.singleton → y.charge ≤ 2) := by
  obtain ⟨⟨l,r⟩,m,g⟩ := List.mem_filterMap.mp i
  obtain ⟨⟨c,f⟩,n,w⟩ := List.mem_filterMap.mp j
  obtain ⟨p,q⟩ := List.of_mem_zip m
  obtain ⟨h1,h2⟩ := List.of_mem_zip n
  have k1 := List.mem_rotate.mp q
  have k2 := List.mem_rotate.mp h2
  have lt : marker x.centerLeft u (l,r) = .inr x.tip := by
    rw [← marker_emit _ p k1 g]
    simp [anchor,b]
  have rt : marker x.centerLeft u (c,f) = .inl (x.tip+1) := by
    rw [← marker_emit _ h1 k2 w]
    simp [anchor,e,t]
  have ot : marker (!x.centerLeft) u (c,f) = .inr y.tip := by
    rw [← marker_emit _ h1 k2 w]
    simp [anchor,Bool.not_eq_iff.mpr e,a]
  obtain ⟨v1,v2⟩ := unit_columns (k := k) (d := d) (h := h) m n lt rt
  exact local_discount h1 k2 v1 v2 lt rt ot w

end SquareFold.Prior
