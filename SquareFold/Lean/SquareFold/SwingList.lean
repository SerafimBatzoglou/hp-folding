module

public import SquareFold.SwingMatch

/-! A sorted matching from the two ends of a lifted interval. Every
double has two physical endpoints and pays four half contacts. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP Alignment
open Sites (Board)
variable {w : Word} {b : Board w} {L : List Matchup}

def Inside (p q : Matchup) := Gap p.x q.x ∧ Gap q.y p.y

theorem pay (good : ∀ m ∈ L, m.Valid b) (chain : L.Pairwise Inside) :
    ∃ f : Fold w, 2*(L.length:ℤ) ≤ paid f b.sites := by
  let R := L.map Matchup.offer
  have data : ∀ m ∈ R, Shape b.n m ∧ SquareFold.Directed.Marks b m ∧
      1 < inner b.n m ∧ 1 < outer b.n m ∧ m.charge = 4 ∧ m.singleton = false := by
    intro m hm
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp hm
    have a := good p h
    exact ⟨a.shape,a.marks,a.clear.1,a.clear.2,by unfold Matchup.offer; split <;> rfl,
      by unfold Matchup.offer; split <;> rfl⟩
  have follows : R.Pairwise (fun x y => Entry b.n x y ∧ nested b.n x y) := by
    apply List.pairwise_map.mpr
    exact chain.imp_of_mem fun _ j h =>
      Matchup.follows h.1 h.2 (by have := (good _ j).gap.1; omega)
  have draw : Drawable b.n R := by
    refine ⟨fun _ i => (data _ i).1,?_,(follows.imp fun h => h.1).isChain,
      (follows.imp fun h => h.2).isChain,fun _ i => lt_trans (by decide) (data _ i).2.2.1⟩
    intro m i
    obtain ⟨_,_,_,_,p,s⟩ := data _ i
    simp [startPrice,p,s]
  obtain ⟨f,a⟩ := SquareFold.Directed.pay_list draw (fun _ i => (data _ i).2.1)
  have z : bill b.n R = 4*(R.length:ℤ) := by
    have all : R.map Match.charge = R.map (fun _ => (4:ℤ)) :=
      List.map_congr_left fun _ h => (data _ h).2.2.2.2.1
    have val : tally R Match.charge = 4*(R.length:ℤ) := by
      rw [tally,all,List.map_const',List.sum_replicate,nsmul_eq_mul,mul_comm]
    cases e : R with
    | nil => simp [bill]
    | cons x T =>
      rw [e] at data val
      have u := (data x List.mem_cons_self).2.2.2.1
      have v := (data _ (List.getLast_mem (by simp))).2.2.1
      rw [bill,val,Drawing.Opening.loss,Drawing.Opening.loss]
      split_ifs <;> omega
  have len : R.length = L.length := List.length_map _
  exact ⟨f,by omega⟩

def Tight (n : ℤ) (T : Finset ℤ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x < y → Gap x y ∧ y+4 ≤ x+n

def Before (A B : Finset ℤ) : Prop := ∀ x ∈ A, ∀ y ∈ B, x < y

def Group (b : Board w) (T : Finset ℤ) (i : Bool) (A : Finset ℤ) : Prop :=
  A ⊆ T ∧ ∀ x ∈ A, Hit b i x

variable {T A B C D : Finset ℤ} {i : Bool}

def zipEnds (i : Bool) (A D : Finset ℤ) : List Matchup :=
  ((A.sort (· ≤ ·)).zip (D.sort (· ≤ ·)).reverse).map fun p => ⟨i,p.1,p.2⟩

theorem size (i : Bool) (A D : Finset ℤ) :
    (zipEnds i A D).length = min A.card D.card := by simp [zipEnds]

theorem mem {m : Matchup} (h : m ∈ zipEnds i A D) : m.direct = i ∧ m.x ∈ A ∧ m.y ∈ D := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  obtain ⟨k,l,rfl⟩ := List.getElem_of_mem hj
  rw [List.getElem_zip]
  refine ⟨rfl,?_,?_⟩
  · exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp (List.getElem_mem _))

theorem valid (t : Tight b.n T) (a : Group b T i A) (d : Group b T (!i) D) (ad : Before A D)
    {m : Matchup} (h : m ∈ zipEnds i A D) : m.Valid b := by
  obtain ⟨e,l,r⟩ := mem h
  have j := t _ (a.1 l) _ (d.1 r) (ad _ l _ r)
  exact ⟨by rw [e]; exact a.2 _ l,by rw [e]; exact d.2 _ r,j.1,j.2⟩

theorem ordered (t : Tight b.n T) (a : Group b T i A) (d : Group b T (!i) D) :
    (zipEnds i A D).Pairwise Inside := by
  have sort : (zipEnds i A D).Pairwise (fun p q => p.x < q.x ∧ q.y < p.y) := by
    apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem]
    intro j k hj hk e
    rw [List.getElem_zip,List.getElem_zip]
    have z : (D.sort (· ≤ ·)).reverse.Pairwise (fun x y => y < x) :=
      List.pairwise_reverse.mpr D.sortedLT_sort.pairwise
    exact ⟨List.pairwise_iff_getElem.mp A.sortedLT_sort.pairwise _ _ _ _ e,
      List.pairwise_iff_getElem.mp z _ _ _ _ e⟩
  exact sort.imp_of_mem fun p q e =>
    ⟨(t _ (a.1 (mem p).2.1) _ (a.1 (mem q).2.1) e.1).1,
     (t _ (d.1 (mem q).2.2) _ (d.1 (mem p).2.2) e.2).1⟩

theorem together (t : Tight b.n T) (a : Group b T i A) (d : Group b T (!i) D)
    (u : Group b T (!i) B) (c : Group b T i C)
    (ab : Before A B) (cd : Before C D) (ad : Before A D) (bc : Before B C) :
    ∃ f : Fold w, 2*((min A.card D.card:ℕ)+(min B.card C.card:ℕ):ℤ) ≤ paid f b.sites := by
  have c' : Group b T (!(!i)) C := by simpa
  have z : (zipEnds i A D ++ zipEnds (!i) B C).Pairwise Inside := by
    refine List.pairwise_append.mpr ⟨ordered t a d,ordered t u c',?_⟩
    intro x p y q
    obtain ⟨_,l,r⟩ := mem p
    obtain ⟨_,v,w'⟩ := mem q
    exact ⟨(t _ (a.1 l) _ (u.1 v) (ab _ l _ v)).1,
      (t _ (c.1 w') _ (d.1 r) (cd _ w' _ r)).1⟩
  have h := pay (b := b) (fun m j => (List.mem_append.mp j).elim
    (valid t a d ad) (valid t u c' bc)) z
  simpa only [List.length_append,size,Nat.cast_add] using h

end SquareFold.Swing
