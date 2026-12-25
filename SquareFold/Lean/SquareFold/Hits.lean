module

public import SquareFold.Search

/-! The search attains the required contacts without knowing an optimal
fold. A competing fold only supplies witnesses for this proof. -/
@[expose] public section
namespace SquareFold.Fan
open SquareHP

variable {w : Word} {i j k l : Idx w} {f : Fold w}

theorem mates_le_score (g : Fold w) (hi : i ∈ hs w) :
    (g.mates i).card ≤ g.score := by
  rw [← g.score_side (evenIdx i)]
  exact Finset.single_le_sum (f := fun a => (g.mates a).card)
    (fun _ _ => Nat.zero_le _) (mem_side.mpr ⟨hi,rfl⟩)

theorem transfer (g : Fold w) (hj : j ∈ f.mates i)
    (h : Adj (g.pos i) (g.pos j)) : j ∈ g.mates i :=
  g.mem_mates.mpr ⟨(f.mem_mates.mp hj).1,(f.mem_mates.mp hj).2.1,h⟩

theorem gap (hj : j ∈ f.mates i) :
    i.val%2 ≠ j.val%2 ∧ ¬Along i j :=
  ⟨f.adj_parity (f.mem_mates.mp hj).2.2,(f.mem_mates.mp hj).2.1⟩

def time (rev : Bool) (o : ℤ) (j : Idx w) :=
  if rev then o-j.val else (j.val : ℤ)-o

theorem one (hi : i ∈ hs w) (hj : j ∈ f.mates i) : 1 ≤ (search w).score := by
  obtain ⟨ne,sep⟩ := gap hj
  unfold Along at sep
  let rev := decide (j.val < i.val)
  let u := time rev i.val j / 2
  have h : 1 ≤ u ∧ u ≤ w.length ∧ time rev i.val j = 2*u+1 := by
    simp only [u,time,rev,decide_eq_true_eq]
    split <;> omega
  let g := draw w rev i.val h.1 (v := 1) (by decide) (x := 0) (by decide) (by decide)
  have adj : Adj (g.pos i) (g.pos j) := by
    have z := turn_points h.1 (v := 1) (by decide) (x := 0) (by decide) (by decide)
    change Adj (turn u 1 0 (time rev i.val i)) (turn u 1 0 (time rev i.val j))
    rw [show time rev i.val i = 0 by simp [time],h.2.2,z.1,z.2.1]
    decide
  have t : 0 < (g.mates i).card := Finset.card_pos.mpr ⟨j,transfer g hj adj⟩
  exact t.trans_le (le_trans (mates_le_score g hi) (tried_turn rev h.1 (by decide)
    (by decide) (by decide) (by omega) (by omega) h.2.1 (by omega)))

theorem two_at (hi : i ∈ hs w) (hj : j ∈ f.mates i) (hk : k ∈ f.mates i)
    (neq : j ≠ k) (rev : Bool) (o x : ℤ) (ho : 0 ≤ o) (hl : o ≤ w.length)
    (hx : x = 0 ∨ x = 1) (u v : ℤ)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (ul : u ≤ w.length) (vl : v ≤ w.length)
    (e₁ : time rev o i = if x=0 then 0 else 2*u+1)
    (e₂ : time rev o j = if x=0 then 2*u+1 else 0)
    (e₃ : time rev o k = 2*u+1+2*v+x) :
    2 ≤ (search w).score := by
  have c : 0 ≤ x := by omega
  have d : x ≤ 1 := by omega
  let g := draw w rev o hu hv c d
  have z := turn_points hu hv c d
  have a : Adj (g.pos i) (g.pos j) ∧ Adj (g.pos i) (g.pos k) := by
    change Adj (turn u v x (time rev o i)) (turn u v x (time rev o j)) ∧
      Adj (turn u v x (time rev o i)) (turn u v x (time rev o k))
    rw [e₁,e₂,e₃,z.2.2]
    split
    · rw [z.1,z.2.1,show x=0 by omega]; decide
    · rw [z.1,z.2.1,show x=1 by omega]; decide
  have t : 1 < (g.mates i).card :=
    Finset.one_lt_card.mpr ⟨j,transfer g hj a.1,k,transfer g hk a.2,neq⟩
  exact le_trans t (le_trans (mates_le_score g hi) (tried_turn rev hu hv c d ho hl ul vl))

theorem two_ordered (hi : i ∈ hs w) (hj : j ∈ f.mates i) (hk : k ∈ f.mates i)
    (lt : j.val < k.val) : 2 ≤ (search w).score := by
  obtain ⟨ej,sj⟩ := gap hj
  obtain ⟨ek,sk⟩ := gap hk
  unfold Along at sj sk
  have neq : j ≠ k := by intro e; subst k; omega
  by_cases l : i.val < j.val
  · apply two_at hi hj hk neq false i.val 0 (by omega) (by omega) (Or.inl rfl)
      (((j.val:ℤ)-i.val)/2) (((k.val:ℤ)-j.val)/2) <;> (try simp only [time, Bool.false_eq_true,
        ↓reduceIte]) <;> omega
  by_cases r : k.val < i.val
  · apply two_at hi hk hj neq.symm true i.val 0 (by omega) (by omega) (Or.inl rfl)
      (((i.val:ℤ)-k.val)/2) (((k.val:ℤ)-j.val)/2) <;> (try simp only [time,↓reduceIte]) <;> omega
  apply two_at hi hj hk neq false j.val 1 (by omega) (by omega) (Or.inr rfl)
    (((i.val:ℤ)-j.val)/2) (((k.val:ℤ)-i.val)/2) <;> (try simp only [time, Bool.false_eq_true,
      one_ne_zero,↓reduceIte]) <;> omega

theorem two (hi : i ∈ hs w) (h : 2 ≤ (f.mates i).card) : 2 ≤ (search w).score := by
  obtain ⟨j,hj,k,hk,ne⟩ := Finset.one_lt_card.mp h
  rcases lt_or_gt_of_ne (mt Fin.ext ne) with e|e
  · exact two_ordered hi hj hk e
  · exact two_ordered hi hk hj e

theorem three_ordered (hi : i ∈ hs w) (zero : i.val = 0)
    (hj : j ∈ f.mates i) (hk : k ∈ f.mates i) (hl : l ∈ f.mates i)
    (lt : j.val < k.val) (lt' : k.val < l.val) : 3 ≤ (search w).score := by
  obtain ⟨ej,sj⟩ := gap hj
  obtain ⟨ek,_⟩ := gap hk
  obtain ⟨el,_⟩ := gap hl
  unfold Along at sj
  let u := (j.val:ℤ)/2
  let v := ((k.val:ℤ)-j.val)/2
  let z := ((l.val:ℤ)-k.val)/2
  have a : 1 ≤ u := by unfold u; omega
  have b : 1 ≤ v := by unfold v; omega
  have c : 1 ≤ z := by unfold z; omega
  let g := atStart w a b c
  obtain ⟨p₀,p₁,p₂,p₃⟩ := triple_points a b c
  have e₀ : (i.val:ℤ) = 0 := by omega
  have e₁ : (j.val:ℤ) = 2*u+1 := by unfold u; omega
  have e₂ : (k.val:ℤ) = 2*u+1+2*v := by unfold v; omega
  have e₃ : (l.val:ℤ) = 2*u+1+2*v+2*z := by unfold z; omega
  have hits : Adj (g.pos i) (g.pos j) ∧ Adj (g.pos i) (g.pos k) ∧ Adj (g.pos i) (g.pos l) := by
    simp only [g,atStart,e₀,e₁,e₂,e₃,p₀,p₁,p₂,p₃]
    decide
  have t : 2 < (g.mates i).card := by
    refine Finset.two_lt_card.mpr ⟨j,transfer g hj hits.1,k,transfer g hk hits.2.1,
      l,transfer g hl hits.2.2,?_,?_,?_⟩ <;> rw [Ne,Fin.ext_iff] <;> omega
  exact le_trans t (le_trans (mates_le_score g hi)
    (tried_triple a b c (by omega) (by omega) (by omega)))

theorem three (hi : i ∈ hs w) (zero : i.val = 0) (h : 3 ≤ (f.mates i).card) :
    3 ≤ (search w).score := by
  obtain ⟨j,hj,k,hk,l,hl,jk,jl,kl⟩ := Finset.two_lt_card.mp h
  rw [Ne,Fin.ext_iff] at jk jl kl
  by_cases a : j.val < k.val
  · by_cases b : k.val < l.val
    · exact three_ordered hi zero hj hk hl a b
    by_cases d : j.val < l.val
    · exact three_ordered hi zero hj hl hk d (by omega)
    exact three_ordered hi zero hl hj hk (by omega) a
  by_cases b : j.val < l.val
  · exact three_ordered hi zero hk hj hl (by omega) b
  by_cases d : k.val < l.val
  · exact three_ordered hi zero hk hl hj d (by omega)
  exact three_ordered hi zero hl hk hj (by omega) (by omega)

end SquareFold.Fan
