module

public import HP3D.LowMatch

/-! Exact run decomposition of a linear gap segment, including its last H. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

def sizes : ℕ → Gaps → List ℕ
  | m, [] => [m]
  | m, k::a => if k = 0 then sizes (m+1) a else m :: sizes 1 a

def active (m : ℕ) := decide (3 ≤ m)
def many (m : ℕ) := decide (4 ≤ m)
def nonsingle (m : ℕ) := decide (2 ≤ m)

theorem sum_sizes (a : Gaps) (m : ℕ) :
    (sizes m a).sum = a.length + m := by
  induction a generalizing m with
  | nil => simp [sizes]
  | cons k a ih =>
    rw [sizes,List.length_cons]
    split <;> simp only [ih,List.sum_cons] <;> omega

theorem size_count (a : Gaps) (m : ℕ) :
    (sizes m a).length = positives a + 1 := by
  induction a generalizing m with
  | nil => simp [sizes,positives]
  | cons k a ih =>
    by_cases h : k = 0 <;> simp [sizes,h,ih,positives,add_comm]

theorem all_pos (a : Gaps) (m : ℕ) (h : 0 < m) : ∀ q ∈ sizes m a, 0 < q := by
  induction a generalizing m with
  | nil => simpa [sizes] using h
  | cons k a ih =>
    rw [sizes]
    split
    · exact ih _ (by omega)
    simp only [List.mem_cons]
    rintro q (rfl|e)
    · exact h
    exact ih _ (by decide) _ e

def excess (l : List ℕ) := (l.map (fun m => m-2)).sum

theorem divide (l : List ℕ) (h : ∀ q ∈ l, 0 < q) :
    l.sum = l.length + l.countP nonsingle + excess l := by
  induction l with
  | nil => simp [excess]
  | cons q l ih =>
    have v := h q List.mem_cons_self
    specialize ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
    simp only [excess,List.sum_cons,List.length_cons,List.map_cons,List.countP_cons,
      nonsingle,decide_eq_true_eq] at ih ⊢
    split <;> omega

theorem mass (a : Gaps) :
    positives a + (sizes 1 a).countP nonsingle + excess (sizes 1 a) = a.length := by
  have h := divide _ (all_pos a 1 (by decide))
  rw [sum_sizes,size_count] at h
  omega

def age (a : Gaps) : ℕ → ℕ
  | 0 => 3
  | i+1 => if positive a i then 1 else age a i + 1

def event (f : ℕ → Bool) : Test := fun a i => positive a i && f (age a i)

theorem exact_count (f : ℕ → Bool) (a : Gaps) (s n : ℕ) (e : s+n ≤ a.length) :
    (sizes (age a s) (segment a s n)).countP f =
      count (event f) a s n + if f (age a (s+n)) then 1 else 0 := by
  induction n generalizing s with
  | zero => simp [segment,sizes,count,List.countP_cons]
  | succ n ih =>
    have l : s < a.length := by omega
    have p : segment a s (n+1) = a[s] :: segment a (s+1) n := by
      rw [segment,List.drop_eq_getElem_cons l,List.take_succ_cons]; rfl
    have h := ih (s+1) (by omega)
    rw [count_cons,p,sizes,show s+(n+1)=s+1+n by omega]
    rw [age] at h
    by_cases z : a[s] = 0 <;>
      simp only [event,positive,Scan.gap,List.getElem?_eq_getElem l,Option.getD_some,
        ne_eq,z,not_true_eq_false,not_false_eq_true,decide_false,decide_true,Bool.false_and,
        Bool.true_and,Bool.false_eq_true,ite_false,ite_true,List.countP_cons] at h ⊢ <;> omega

theorem change (f : ℕ → Bool) (a : Gaps) (m r : ℕ) :
    (sizes m a).countP f ≤ (sizes r a).countP f + 1 := by
  induction a generalizing m r with
  | nil => simp only [sizes,List.countP_cons,List.countP_nil]; split_ifs <;> omega
  | cons k a ih =>
    rw [sizes,sizes]
    split
    · exact ih _ _
    simp only [List.countP_cons]
    split_ifs <;> omega

theorem approximate (f : ℕ → Bool) (a : Gaps) (s n : ℕ) (e : s+n ≤ a.length) :
    (sizes 1 (segment a s n)).countP f ≤ count (event f) a s n + 2 ∧
    count (event f) a s n ≤ (sizes 1 (segment a s n)).countP f + 1 := by
  have := exact_count f a s n e
  have := change f (segment a s n) 1 (age a s)
  have := change f (segment a s n) (age a s) 1
  split_ifs at * <;> omega

end
end HP3D.Profile.Runs
