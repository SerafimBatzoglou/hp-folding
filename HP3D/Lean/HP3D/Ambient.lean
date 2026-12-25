module

public import HP3D.Coupled

/-! Apply the variance argument to any finite family of indicators
of the original word. The block remembers its absolute position.
In particular the two matchings need never be recomputed at a cut. -/
@[expose] public section
namespace HP3D.Profile
open Finset

abbrev Test := Gaps → ℕ → Bool

def count (f : Test) (a : Gaps) (s n : ℕ) :=
  ∑ j ∈ range n, if f a (s+j) then 1 else 0

noncomputable def mean (f : Test) (a : Gaps) (s n : ℕ) : ℝ := count f a s n / (n : ℝ)

def segment (a : Gaps) (s n : ℕ) := (a.drop s).take n

def label (T : Finset Test) (a : Gaps) (s n : ℕ) : Marked (↥T) :=
  List.ofFn fun i : Fin n => (Scan.gap a (s+i.val), fun f : ↥T => f.val a (s+i.val))

variable {T : Finset Test} {a : Gaps} {s n : ℕ}

@[simp] theorem label_len : (label T a s n).length = n := List.length_ofFn

theorem size (e : s+n ≤ a.length) : (segment a s n).length = n := by
  rw [segment,List.length_take,List.length_drop,min_eq_left (by omega)]

theorem plain (T : Finset Test) (e : s+n ≤ a.length) : raw (label T a s n) = segment a s n := by
  apply List.ext_getElem (by rw [raw,List.length_map,label_len,size e])
  intro i l _
  rw [raw,List.length_map,label_len] at l
  simp only [raw,List.getElem_map,label,List.getElem_ofFn,segment,List.getElem_take,
    List.getElem_drop,Scan.gap,List.getElem?_eq_getElem (show s+i < a.length by omega)]
  rfl

theorem density_label (f : ↥T) :
    density (label T a s n) f = mean f.val a s n := by
  rw [density,label_len,mass,label,List.countP_ofFn,card_filter,mean,count]
  congr 2
  exact Fin.sum_univ_eq_sum_range (fun i => if f.val a (s+i) then 1 else 0) n

theorem label_piece (m i : ℕ) (e : i*m+m ≤ n) :
    piece (label T a s n) m i = label T a (s+i*m) m := by
  apply List.ext_getElem
  · rw [piece,List.length_take,List.length_drop,label_len,label_len,min_eq_left (by omega)]
  intro j _ _
  simp only [piece,List.getElem_take,List.getElem_drop,label,List.getElem_ofFn,
    add_assoc]

theorem infix_label {u : Marked (↥T)} (h : u <:+: label T a 0 a.length) :
    ∃ start, start+u.length ≤ a.length ∧ u = label T a start u.length := by
  obtain ⟨l,r,e⟩ := h
  have n := congrArg List.length e
  rw [label_len,List.length_append,List.length_append] at n
  refine ⟨l.length,by omega,List.ext_getElem (by rw [label_len]) ?_⟩
  intro j hj _
  have k : (l ++ u ++ r)[l.length+j]? = (label T a 0 a.length)[l.length+j]? := by rw [e]
  rw [List.getElem?_append_left (by simp [hj]),List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem (by rw [label_len]; omega),Option.some.injEq] at k
  rw [k]
  simp only [label,List.getElem_ofFn,zero_add]

def family (T : Finset Test) : Family (↥T) where
  valid u := ∃ a, u <:+: label T a 0 a.length
  mark a := by
    refine ⟨label T a 0 a.length,⟨a,[],[],by simp⟩,?_⟩
    rw [plain T (by omega)]
    simp [segment]
  inheritMarks h k := by
    obtain ⟨a,e⟩ := h
    exact ⟨a,k.trans e⟩

theorem criteria (T : Finset Test) (k q base : ℕ) (ε : ℝ)
    (hq : 0 < q) (hb : 0 < base) (he : 0 < ε)
    (h : ∀ (a : Gaps) (s m : ℕ), base ≤ m → s+q*m ≤ a.length →
      (∀ i < q, ∀ f ∈ T, |mean f a (s+i*m) m - mean f a s (q*m)| < ε) →
      ((q*m : ℕ) : ℤ) ≤ 10*gain k (segment a s (q*m))) : Homogeneous := by
  refine ⟨↥T,family T,k,q,base,ε,inferInstance,hq,hb,he,?_⟩
  intro m u hm hu len uniform
  obtain ⟨a,ha⟩ := hu
  obtain ⟨s,b,e⟩ := infix_label ha
  rw [len] at b e
  have g := h a s m hm b fun i hi f hf => by
    have l := Nat.mul_le_mul_right m hi
    rw [Nat.succ_mul] at l
    have r := uniform ⟨i,hi⟩ ⟨f,hf⟩
    rw [e,label_piece _ _ l,density_label,density_label] at r
    exact r
  rw [surplus,e,label_len,plain T b]
  exact_mod_cast g

end HP3D.Profile
