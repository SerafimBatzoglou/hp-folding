module

public import FccHP.Count
public import FccHP.Link

/-! Exact local losses, including double marks and unoccupied neighbors. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} (f : Fold w) {x y z : Site}

def covered (x y : Site) := (f.opps x).filter (Touch y)
def credit (x : Site) := ∑ y ∈ f.marks x, (f.covered x y).card
def loss (x : Site) := (f.opps x).card + f.extra x - f.credit x
def Good (x : Site) := f.loss x = 0

set_option maxHeartbeats 700000 in
theorem credit_local (x : Site) :
    f.credit x ≤ (f.opps x).card + f.extra x ∧
    (f.credit x = (f.opps x).card + f.extra x →
      (∀ u ∈ f.opps x, ∃ v ∈ f.marks x, Touch v u) ∧
      (∀ u ∈ f.marks x, ∀ v ∈ f.marks x, u ≠ v →
       Adj u v ∧ shared x u v ⊆ f.opps x)) := by
  have bound := f.marks_le x
  have sub (v : Site) : f.covered x v ⊆ f.opps x := Finset.filter_subset _ _
  rcases (show (f.marks x).card = 0 ∨ (f.marks x).card = 1 ∨
      (f.marks x).card = 2 by omega) with h|h|h
  ·
    have empty := Finset.card_eq_zero.mp h
    have c : f.credit x = 0 := by rw [credit,empty,Finset.sum_empty]
    rw [c]
    refine ⟨Nat.zero_le _, fun eq => ?_⟩
    have o : f.opps x = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [o,empty]
    simp
  ·
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h
    rw [credit, extra, h, ha, Finset.sum_singleton]
    simp only [show (1 : ℕ) ≠ 2 by decide, ite_false, Nat.add_zero]
    refine ⟨Finset.card_le_card (sub a), fun eq => ⟨?_,?_⟩⟩
    · intro u hu
      have e := Finset.eq_of_subset_of_card_le (sub a) eq.ge
      rw [← e] at hu
      exact ⟨a,Finset.mem_singleton_self _,(Finset.mem_filter.mp hu).2⟩
    · simp
  ·
    obtain ⟨a,b,ne,e⟩ := Finset.card_eq_two.mp h
    have main (u v : Site) (n : u ≠ v) (m : f.marks x = {u,v}) :
        f.credit x ≤ (f.opps x).card + f.extra x ∧
        (f.credit x = (f.opps x).card + f.extra x →
          f.covered x u ∪ f.covered x v = f.opps x ∧ Adj u v ∧ shared x u v ⊆ f.opps x) := by
      have left := (f.mem_opps.mp (f.marks_subset x
        (show u ∈ f.marks x by rw [m]; simp))).1
      have right := (f.mem_opps.mp (f.marks_subset x
        (show v ∈ f.marks x by rw [m]; simp))).1
      have U := Finset.union_subset (sub u) (sub v)
      have I : f.covered x u ∩ f.covered x v ⊆ shared x u v := by
        intro t ht
        obtain ⟨l,r⟩ := Finset.mem_inter.mp ht
        obtain ⟨o,t1⟩ := Finset.mem_filter.mp l
        exact Finset.mem_filter.mpr ⟨mem_star.mpr (f.mem_opps.mp o).1,
          t1,(Finset.mem_filter.mp r).2⟩
      obtain ⟨le,adj⟩ := shared_bound left right n
      have lu := Finset.card_le_card U
      have li := Finset.card_le_card I
      have count := Finset.card_union_add_card_inter (f.covered x u) (f.covered x v)
      have card : f.credit x = (f.covered x u).card + (f.covered x v).card := by
        rw [credit, m, Finset.sum_pair n]
      have cost : f.extra x = 3 := by simp [extra,h]
      refine ⟨by omega,fun eq => ⟨Finset.eq_of_subset_of_card_le U (by omega),adj (by omega),?_⟩⟩
      rw [← Finset.eq_of_subset_of_card_le I (by omega)]
      exact Finset.Subset.trans Finset.inter_subset_left (sub u)
    obtain ⟨le,sat⟩ := main a b ne e
    refine ⟨le,fun eq => ⟨?_,?_⟩⟩
    · intro t ht
      rw [← (sat eq).1] at ht
      rcases Finset.mem_union.mp ht with l|r
      · exact ⟨a,by rw [e]; simp,(Finset.mem_filter.mp l).2⟩
      · exact ⟨b,by rw [e]; simp,(Finset.mem_filter.mp r).2⟩
    · intro u hu v hv n
      have m : f.marks x = {u,v} :=
        (Finset.eq_of_subset_of_card_le
          (show ({u,v} : Finset Site) ⊆ f.marks x by
            simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨hu,hv⟩)
          (by rw [h,Finset.card_pair n])).symm
      exact ((main u v n m).2 eq).2


theorem loss_eq (x : Site) :
    f.loss x + f.credit x = (f.opps x).card + f.extra x :=
  Nat.sub_add_cancel (f.credit_local x).1

theorem Good.covers {f : Fold w} (g : f.Good x) (h : y ∈ f.opps x) :
    ∃ v ∈ f.marks x, Touch v y := by
  have eq := f.loss_eq x
  rw [show f.loss x = 0 from g, Nat.zero_add] at eq
  exact ((f.credit_local x).2 eq).1 _ h

theorem Good.double {f : Fold w} (g : f.Good x)
    (a : y ∈ f.marks x) (b : z ∈ f.marks x) (n : y ≠ z) :
    Adj y z ∧ shared x y z ⊆ f.opps x := by
  have eq := f.loss_eq x
  rw [show f.loss x = 0 from g, Nat.zero_add] at eq
  exact ((f.credit_local x).2 eq).2 _ a _ b n

end FccHP.Fold
