module
public import TriAPX.WidthTime

/-! Two full binary masks give a possibly partial increasing matching.
Surjectivity on the set of diagrams handles unequal mask weights too. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Finset Code

abbrev Mask (n : ℕ) := Fin n → Fin 2

def ones {n : ℕ} (a : Mask n) := (range n).filter fun i => letterAt a i = 1
def matchesOf {n : ℕ} (a b : Mask n) := pairUp (ones a) (ones b)

theorem encodeMask {n : ℕ} {X : Finset ℕ} (h : X ⊆ range n) :
    ∃ a : Mask n, ones a = X := by
  refine ⟨fun i => if i.val ∈ X then 1 else 0,?_⟩
  ext i
  rw [ones,mem_filter,mem_range]
  by_cases p : i < n
  · by_cases t : i ∈ X <;> simp [letterAt,p,t]
  have e : i ∉ X := fun q => p (mem_range.mp (h q))
  simp [p,e]

theorem chain_pairs (X Y : Finset ℕ) : Chain (pairUp X Y) := by
  intro e he d hd ne
  obtain ⟨s,u⟩ := mem_filter.mp he
  obtain ⟨t,v⟩ := mem_filter.mp hd
  obtain ⟨a,b⟩ := mem_product.mp s
  obtain ⟨c,f⟩ := mem_product.mp t
  have less {T : Finset ℕ} {i j : ℕ} (b : j ∈ T) (l : rank T i < rank T j) : i < j := by
    rcases lt_trichotomy i j with m|m|m
    · exact m
    · rw [m] at l; omega
    exact ((rank_lt b m).not_ge l.le).elim
  rcases lt_trichotomy (rank X e.1) (rank X d.1) with l|l|l
  · exact .inl ⟨less c l,less f (by rwa [←u,←v])⟩
  · exact (ne (Prod.ext (Code.rank_unique a c l)
      (Code.rank_unique b f (u.symm.trans (l.trans v))))).elim
  exact .inr ⟨less a l,less b (by rwa [←v,←u])⟩

theorem match_mem {n : ℕ} (a b : Mask n) : matchesOf a b ∈ diagrams (range n) := by
  refine (chain_pairs _ _).mem ?_
  intro e h
  obtain ⟨p,t⟩ := mem_product.mp (mem_filter.mp h).1
  exact ⟨(mem_filter.mp p).1,(mem_filter.mp t).1⟩

theorem all_matches (n : ℕ) (r : Pairs → Prop) :
    (∀ a b : Mask n, r (matchesOf a b)) ↔ ∀ D ∈ diagrams (range n), r D := by
  constructor
  · intro h D d
    obtain ⟨⟨X,Y⟩,s,rfl⟩ := mem_image.mp (mem_filter.mp d).1
    obtain ⟨x,y⟩ := mem_product.mp s
    obtain ⟨a,rfl⟩ := encodeMask (mem_powerset.mp x)
    obtain ⟨b,rfl⟩ := encodeMask (mem_powerset.mp y)
    exact h a b
  exact fun h a b => h _ (match_mem a b)

theorem match_sum {n : ℕ} (a b : Mask n) :
    (∑ i : Fin n, ∑ j : Fin n, if (i.val,j.val) ∈ matchesOf a b then 1 else 0) =
      (matchesOf a b).card := by
  let D := matchesOf a b
  have sub : D ⊆ range n ×ˢ range n := fun _ e => mem_product.mpr (members (match_mem a b) e)
  have eq : ((range n ×ˢ range n).filter fun e => e ∈ D) = D := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr sub]
  have t := card_filter (fun e => e ∈ D) (range n ×ˢ range n)
  rw [eq,sum_product,← Fin.sum_univ_eq_sum_range] at t
  refine Eq.trans ?_ t.symm
  exact sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range
    (fun j => if (i.val,j) ∈ D then 1 else 0) n

end TriAPX.Program
