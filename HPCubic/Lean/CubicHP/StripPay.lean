module

public import CubicHP.StripEdges

/-! Combine the strip ledger with two distinct contacts supplied by
the turns. Turn contacts must use at least one internal mark. -/
@[expose] public section
namespace CubicHP.Ratio.Double
open Weave

def times (u v : Clock) (k : Edge) : Edge := (u k.1,v k.2)

def paySet (h : ℕ) (u v : Clock) : Finset ℕ :=
  if u h+1 = v 0 then (Finset.range (3*h-2)).erase 3 else Finset.range (3*h-2)

structure Bonus (h : ℕ) (u v : Clock) (x y : Line) (k : Edge) : Prop where
  front : last h false ≤ k.1 ∧ k.1 ≤ h-last h true
  rear : last h true ≤ k.2 ∧ k.2 ≤ h+2-last h false
  new : (last h false < k.1 ∧ k.1 < h-last h true) ∨
    (last h true < k.2 ∧ k.2 < h+2-last h false)
  touch : Adj (x (u k.1)) (y (v k.2))

structure Turns (h : ℕ) (u v : Clock) (x y : Line) : Prop extends Tips h u v x y where
  two : ∃ j k, j ≠ k ∧ Bonus h u v x y j ∧ Bonus h u v x y k

variable {h i j n : ℕ} {k r : Edge} {H : ℕ → Prop} {u v : Clock} {x y f : Line}

theorem Asc.inj (p : Asc u n) (a : i ≤ n) (b : j ≤ n) (e : u i = u j) : i = j := by
  rcases lt_trichotomy i j with t|t|t
  · exact False.elim ((p.strict i j t b).ne e)
  · exact t
  exact False.elim ((p.strict j i t a).ne e.symm)

theorem pay_card (b : 4 ≤ h) (u v : Clock) :
    (paySet h u v).card + 2 = 3*h - fee h u v := by
  unfold paySet fee
  split
  · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),Finset.card_range]
    omega
  rw [Finset.card_range]
  omega

theorem paid_mem (l : i ∈ paySet h u v) : i < 3*h-2 ∧ (u h+1 = v 0 → i ≠ 3) := by
  unfold paySet at l
  split at l <;> simp [Finset.mem_erase] at l <;> omega

def Admissible (h : ℕ) (k : Edge) := k.1 ≤ h ∧ k.2 ≤ h+2

theorem ordinary_adm (l : 4 ≤ h) (b : i < 3*h-2) : Admissible h (entry h i) := by
  obtain ⟨a,c,_⟩ := columns l b
  exact ⟨(prim_anchor a).1,(sec_anchor c).1⟩

theorem Series.distinct (p : Series H h u v) (a : Admissible h k) (b : Admissible h r)
    (e : times u v k = times u v r) : k = r :=
  Prod.ext (p.primary.inj a.1 b.1 (congrArg Prod.fst e))
    (p.secondary.inj a.2 b.2 (congrArg Prod.snd e))

theorem Series.hit (p : Series H h u v) (a : Admissible h k)
    (b : u h+1 = v 0 → k.1 < h ∨ 0 < k.2) (c : Adj (f (u k.1)) (f (v k.2))) :
    Hit f (v (h+2)) (fun t => H t ∧ u 0 ≤ t) (times u v k) := by
  have l := p.primary.mono (Nat.zero_le _) a.1
  have r := p.noncov a.1 a.2 (by
    by_cases t : u h+1 = v 0
    · exact (b t).imp_right Or.inl
    exact .inr (.inr t))
  exact ⟨p.secondary.mono a.2 le_rfl,r,⟨(p.early _ a.1).2,l⟩,⟨(p.late _ a.2).2,by change u 0 ≤ v k.2; omega⟩,c⟩

namespace Tips
variable (w : Tips h u v x y) (p : Series H h u v)
include w p

theorem base_hit (l : i ∈ paySet h u v) :
    Hit (strip h u v x y) (v (h+2)) (fun t => H t ∧ u 0 ≤ t) (times u v (entry h i)) := by
  obtain ⟨b,r⟩ := paid_mem l
  obtain ⟨s,t,f,g⟩ := columns p.height b
  apply p.hit (ordinary_adm p.height b) (fun e => entry_not_bottom p.height b (r e))
  simp only [entry,w.prim_at p s,w.sec_at p t]
  exact touches f g

theorem bonus_hit (l : Bonus h u v x y k) :
    Hit (strip h u v x y) (v (h+2)) (fun t => H t ∧ u 0 ≤ t) (times u v k) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,_,q⟩ := l
  have high : k.1 ≤ h := by omega
  have low : k.2 ≤ h+2 := by omega
  apply p.hit ⟨high,low⟩ (fun _ => .inr (by have := p.height; simp [last] at c; omega))
  rw [atLeft p (p.primary.mono high le_rfl),w.atRight p (p.secondary.mono (Nat.zero_le _) low),
    left,right,(w.first p).tip (p.primary.mono a high) (p.primary.mono b (by omega)),
    (w.second p).tip (p.secondary.mono c low) (p.secondary.mono d (by omega))]
  exact q

end Tips

namespace Bonus
variable (s : Bonus h u v x y k)
include s

theorem adm : Admissible h k := by
  have := s.front
  have := s.rear
  unfold Admissible
  omega

theorem fresh (p : Series H h u v) (a : i ∈ paySet h u v) :
    times u v k ≠ times u v (entry h i) := by
  intro e
  have b := (paid_mem a).1
  have eq := p.distinct s.adm (ordinary_adm p.height b) e
  have t := s.new
  rw [eq] at t
  simp only [entry] at t
  obtain ⟨f,g,_⟩ := columns p.height b
  have := (prim_anchor f).2
  have := (sec_anchor g).2
  omega

end Bonus

theorem Turns.paid (w : Turns h u v x y) (p : Series H h u v) :
    Paid (strip h u v x y) H h u v := by
  obtain ⟨j,k,d,a,b⟩ := w.two
  let F := fun i => times u v (entry h i)
  let E := (paySet h u v).image F
  have inj : Set.InjOn F (↑(paySet h u v) : Set ℕ) := by
    intro i hi j hj e
    have r := (paid_mem hi).1
    have s := (paid_mem hj).1
    exact entry_inj p.height r s
      (p.distinct (ordinary_adm p.height r) (ordinary_adm p.height s) e)
  have fresh (k) (z : Bonus h u v x y k) : times u v k ∉ E := by
    intro h
    obtain ⟨i,l,q⟩ := Finset.mem_image.mp h
    exact z.fresh p l q.symm
  have diff : times u v j ≠ times u v k := fun e => d (p.distinct a.adm b.adm e)
  refine ⟨w.geometry p,insert (times u v j) (insert (times u v k) E),?_,?_⟩
  · have f : times u v j ∉ insert (times u v k) E := by simp [diff,fresh j a]
    rw [Finset.card_insert_of_notMem f,Finset.card_insert_of_notMem (fresh k b)]
    unfold E
    rw [Finset.card_image_iff.mpr inj,pay_card p.height]
  intro e he
  rcases Finset.mem_insert.mp he with rfl|he
  · exact w.bonus_hit p a
  rcases Finset.mem_insert.mp he with rfl|he
  · exact w.bonus_hit p b
  obtain ⟨i,l,rfl⟩ := Finset.mem_image.mp he
  exact w.base_hit p l

end CubicHP.Ratio.Double
