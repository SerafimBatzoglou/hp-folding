module

public import CubicHP.ReverseLocate

/-! Recovering word occurrences is unambiguous. End runs cannot supply
    ordinary bridges in the outward direction. -/
@[expose] public section
namespace CubicHP
open Letter

theorem Bridge.indices {w : Word} {i p q r j : Idx w} (b : Bridge i p q r j) :
    (p.val = i.val+1 ∧ j.val = i.val+4) ∨
    (i.val = p.val+1 ∧ i.val = j.val+4) := by
  have ne : p.val ≠ r.val := fun e => b.distinct (Fin.ext e)
  have l : i.val ≠ q.val := by
    intro e
    have a := mem_hs.mp b.start
    rw [Fin.ext e,b.qP] at a
    contradiction
  have u : j.val ≠ q.val := by
    intro e
    have a := mem_hs.mp b.stop
    rw [Fin.ext e,b.qP] at a
    contradiction
  have a := b.ip
  have d := b.pq
  have e := b.qr
  have z := b.rj
  unfold Along at a d e z
  omega

namespace Spell
variable {g m b : ℕ} {ss pre post pre' post' : List Strand} {s t : Strand}
  {l r l' r' : List ℕ}

theorem offset_append (g m : ℕ) (p q : List Strand) (s : Strand) :
    offset g m (p++q) s = offset g m p (q.headD s) + offset g m q s := by
  induction p with
  | nil => simp [offset]
  | cons t ts ih =>
    have h : (ts++q).headD s = ts.headD (q.headD s) := by cases ts <;> simp
    rw [List.cons_append,offset,offset,ih,h]
    omega

theorem span_inj (a : l ++ r = l' ++ r') (e : span l = span l') :
    l = l' ∧ r = r' := by
  have aux (x y : List ℕ) (h : span x = span (x++y)) : y = [] := by
    rw [span_append] at h
    cases y with
    | nil => rfl
    | cons q qs =>
      change span x = span x + (6+5*q+span qs) at h
      omega
  rcases List.append_eq_append_iff.mp a with ⟨y,rfl,rfl⟩|⟨y,rfl,rfl⟩
  · simp [aux _ _ e]
  · simp [aux _ _ e.symm]

theorem Address.le (a : Address g m ss b pre s post l r) :
    b ≤ offset g m pre s + span s.gates + 2 := by
  rw [a.index,a.gates,span_append]
  omega

theorem Address.prefix (a : Address g m ss b pre s post l r)
    (d : Address g m ss b pre' t post' l' r')
    (h : ∃ u, pre' = pre ++ u ∧ s::post = u ++ t::post') :
    pre = pre' := by
  obtain ⟨u,rfl,e⟩ := h
  cases u with
  | nil => simp
  | cons v vs =>
    obtain ⟨rfl,_⟩ := List.cons.inj e
    have lt := a.le
    have eq := d.index
    rw [offset_append,List.headD_cons,offset] at eq
    exfalso
    have pos : 4 ≤ steps g m s (vs.headD t) := by unfold steps; omega
    omega

theorem Address.unique (a : Address g m ss b pre s post l r)
    (d : Address g m ss b pre' t post' l' r') :
    pre = pre' ∧ s = t ∧ post = post' ∧ l = l' ∧ r = r' := by
  have e := a.strand.symm.trans d.strand
  have eq : pre = pre' :=
    (List.append_eq_append_iff.mp e).elim (a.prefix d) (fun h => (d.prefix a h).symm)
  subst pre'
  obtain ⟨rfl,rfl⟩ := List.cons.inj (List.append_cancel_left e)
  have i := a.index
  have j := d.index
  exact ⟨rfl,rfl,rfl,span_inj (a.gates.symm.trans d.gates) (by omega)⟩

theorem Address.middle (a : Address g m ss b pre s post l r) :
    ∃ i : Idx (word g m ss), i.val = b ∧ Middle i := by
  have h : At (word g m ss) (offset g m pre s) (l++r) := by
    rw [← a.gates, a.strand]
    exact located ..
  obtain ⟨v,e⟩ := (At.skip l h).front
  let z := offset g m pre s + span l
  have k (i : ℕ) (hi : i = 1 ∨ i = 2 ∨ i = 3) : Hot (word g m ss) (z+i) := by
    unfold z
    rw [← hot_drop,e]
    rcases hi with rfl|rfl|rfl <;> simp
  obtain ⟨i,eq,m⟩ := middle_of_three (k 1 (by simp)) (k 2 (by simp)) (k 3 (by simp))
  exact ⟨i,eq.trans a.index.symm,m⟩

theorem connector_cold (g m : ℕ) (pre : List Strand) (s t : Strand) (post : List Strand)
    (k : ℕ) (lo : 6 ≤ k) (hi : k < 2 + steps g m s t) :
    ¬ Hot (word g m (pre ++ s::t::post)) (offset g m pre s + span s.gates + k) := by
  rw [Nat.add_assoc,← hot_drop,word_drop,emit,← hot_drop,through_drop]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [← hot_drop]
  change ¬ Hot (List.replicate (steps g m s t - 4) P ++ emit g m t post) j
  have lt : j < (List.replicate (steps g m s t - 4) P).length := by
    rw [List.length_replicate]
    omega
  rw [Hot,List.getElem?_append_left lt,List.getElem?_replicate]
  split <;> simp

theorem cold_after (g m : ℕ) (pre : List Strand) (s : Strand) (post : List Strand) :
    ¬ Hot (word g m (pre ++ s::post)) (offset g m pre s + span s.gates + 7) := by
  cases post with
  | cons t ts => exact connector_cold _ _ _ _ _ _ _ (by decide) (by unfold steps; omega)
  | nil =>
    rw [Nat.add_assoc,← hot_drop,word_drop,emit,← hot_drop,through_drop]
    simp [Hot]

theorem cold_before (g m : ℕ) (pre : List Strand) (s : Strand) (post : List Strand)
    (j : ℕ) (eq : offset g m pre s + 1 = j+4) :
    ¬ Hot (word g m (pre ++ s::post)) j := by
  rcases List.eq_nil_or_concat pre with rfl|⟨p,t,rfl⟩
  · rw [offset] at eq
    omega
  rw [List.concat_eq_append,offset_append,List.headD_cons,offset,List.headD_nil,offset] at eq
  have large : 10 ≤ steps g m t s := by unfold steps; omega
  rw [List.concat_eq_append,List.append_assoc,List.singleton_append,
    show j = offset g m p t + span t.gates + (steps g m t s - 1) by omega]
  exact connector_cold _ _ _ _ _ _ _ (by omega) (by omega)

end Spell
end CubicHP
