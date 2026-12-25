module

public import HP3D.Rates

/-! Telescope a winning price through physical layers. Stop when
fewer than ten hydrophobics remain. -/
@[expose] public section
namespace HP3D.Lower.Menu
open FccHP Grid Finset

theorem ones_add (m k n : ℕ) :
    ones m (k+n) = ones m k + ones (m >>> k) n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [← Nat.add_assoc,ones,ones,Nat.testBit_shiftRight,ih,add_assoc]

def Completed (d : Pages) (r : Rate) (a : Gaps) (m : ℕ) (p : Bool) (i : Tile) (x z : ℤ) :=
  ∃ (b : Gaps) (t : ℕ) (c : Gaps) (j : Tile) (u : ℤ) (v : Cell) (B : Finset Site) (e : ℕ),
  a = b ++ [t] ++ c ∧ c.length ≤ 9 ∧
  Stack b (port j p u (z+1)) v B ∧ region j u (z+1) ⊆ B ∧
  Joinable (port i p x z) (port j p u (z+1)) ∧
  links (region i x z) (region j u (z+1)) = crossing p i j ∧
  2*e ≤ volume B + 2*crossing p i j ∧
  r.a*a.length ≤ r.c*e + r.b*ones m a.length + potential d p i m + r.a*9

theorem assemble {d : Pages} {r : Rate} (w : Wins d r)
    (a : Gaps) (m : ℕ) (p : Bool) (i : Tile) (x z : ℤ)
    (h : RowsOK a m) (l : 10 ≤ a.length) : Completed d r a m p i x z := by
  obtain ⟨j,f,g⟩ := w p i m
  obtain ⟨u,ju,eq⟩ := connect p i j x z
  obtain ⟨lo,hi,_⟩ := bounds j p
  have s := layer h j p u (z+1) (by omega) f
  have idx : size j-1 < a.length := by omega
  have split : a.take (size j-1) ++ [a[size j-1]] ++ a.drop (size j) = a := by
    rw [← List.take_succ_eq_append_getElem idx,show size j-1+1 = size j by omega,
      List.take_append_drop]
  have len : a.length = size j + (a.drop (size j)).length := by rw [List.length_drop]; omega
  have ar := congrArg (r.a*·) len
  rw [Nat.mul_add] at ar
  have on := congrArg (fun n => r.b * ones m n) len
  change r.b * ones m a.length = r.b * ones m (size j + (a.drop (size j)).length) at on
  rw [ones_add,Nat.mul_add] at on
  unfold bonus at g
  by_cases enough : 10 ≤ (a.drop (size j)).length
  · obtain ⟨b,t,c,k,y,v,T,e,list,tail,st,sub,join,cross,vol,bill⟩ :=
      assemble w (a.drop (size j)) (m >>> size j) (!p) j u (z+1) (h.drop _) enough
    obtain ⟨walk,add⟩ := push s st join a[size j-1] sub
    rw [region_volume,cross] at add
    refine ⟨_,t,c,j,u,v,_,inside j + crossing p i j + e,?_,tail,walk,
      subset_union_left,ju,eq,by omega,?_⟩
    · rw [list] at split
      simpa only [List.append_assoc] using split.symm
    rw [Nat.mul_add r.c (inside j + crossing p i j)]
    omega
  have last := Nat.mul_le_mul_left r.a (show (a.drop (size j)).length ≤ 9 by omega)
  refine ⟨_,_,_,j,u,_,_,inside j + crossing p i j,split.symm,
    by omega,s,Subset.refl _,ju,eq,?_,by omega⟩
  rw [region_volume]
  omega
termination_by a.length
decreasing_by rw [List.length_drop]; omega

/-- Do not rely on the fictitious initial predecessor or on any
geometric edge in the small tail. -/
theorem charge {d : Pages} {r : Rate} (w : Wins d r)
    (a : Gaps) (m : ℕ) (h : RowsOK a m) :
    r.a*a.length + r.c*positives a ≤
    r.c*(value 4 a + a.length + 42) + r.b*ones m a.length + 511 + r.a*9 := by
  by_cases l : 10 ≤ a.length
  · obtain ⟨b,t,c,j,u,v,B,e,rfl,tl,s,_,_,_,vol,bill⟩ := assemble w a m false 0 0 0 h l
    have geom := s.earns t
    unfold credit gain price at geom
    have val := value_add 4 (b++[t]) c
    have pos := positives_add (b++[t]) c
    have p := pos_le c
    have x := (constants false 0 j).2
    have cost : e + positives (b++[t]++c) ≤ value 4 (b++[t]++c) + (b++[t]++c).length + 42 := by
      rw [List.length_append]
      omega
    have t' := Nat.mul_le_mul_left r.c cost
    rw [Nat.mul_add] at t'
    have := potential_le d false 0 m
    omega
  have := Nat.mul_le_mul_left r.a (show a.length ≤ 9 by omega)
  have := Nat.mul_le_mul_left r.c (show positives a ≤ value 4 a + a.length + 42 by
    have := pos_le a; omega)
  omega

end HP3D.Lower.Menu
