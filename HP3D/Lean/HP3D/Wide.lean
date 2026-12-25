module

public import HP3D.PairDeck

/-! A sheet with two faces, w+1 sites in each row and n+1 levels. -/
@[expose] public section
namespace HP3D.Lower
open FccHP Grid Finset Menu

def Series (a : Gaps) (m : ℕ) := ∀ s n, s+n ≤ a.length →
  Ready (Profile.segment a s n) (m >>> s)

variable {a : Gaps} {m s n : ℕ}

theorem series (e : s+n ≤ a.length) :
    Series (Profile.segment a s n) (Scan.word a (Scan.left a) >>> s) := by
  intro i k h
  rw [Profile.size e] at h
  unfold Profile.segment
  rw [List.drop_take,List.take_take,min_eq_left (by omega),List.drop_drop,
    ← Nat.shiftRight_add]
  exact scan_ready (by omega)

theorem Series.drop (h : Series a m) (k : ℕ) (u : k ≤ a.length) :
    Series (a.drop k) (m >>> k) := by
  intro i n l
  rw [List.length_drop] at l
  rw [Profile.segment,List.drop_drop,← Nat.shiftRight_add]
  exact h _ _ (by omega)

def panel (w : ℕ) (z : ℤ) := bar 0 0 z w ∪ bar 0 1 z w

def wall (w : ℕ) (z : ℤ) : ℕ → Finset Site
  | 0 => panel w z
  | n+1 => panel w z ∪ wall w (z+1) n

theorem ones_mono (m : ℕ) {i j : ℕ} (h : i ≤ j) : ones m i ≤ ones m j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ones_add]
  omega

theorem Series.pair (h : Series a m) (w : ℕ) (l : 2*(w+1) ≤ a.length)
    (y z : ℤ) (hy : y = 0 ∨ y = 1) :
    ∃ B, Stack (a.take (2*w+1)) (pt 0 y z) (pt 0 (1-y) z) B ∧
      Near (panel w z) B (ones m (2*(w+1))) := by
  have f := h 0 w (by omega)
  have g := h (w+1) w (by omega)
  have la := Profile.size (a:=a) (s:=0) (n:=w) (by omega)
  have lb := Profile.size (a:=a) (s:=w+1) (n:=w) (by omega)
  have idx : w < a.length := by omega
  obtain ⟨B,r,q⟩ := paired f g 0 y 0 (1-y) z a[w] (by
    rw [la,lb]; unfold aligns; omega)
  rw [la,lb,Nat.shiftRight_zero] at q
  have b : bar 0 y z w ∪ bar 0 (1-y) z w = panel w z := by
    rcases hy with rfl|rfl
    · rfl
    rw [panel,union_comm]; rfl
  rw [b] at q
  have c : ones m w + ones (m >>> (w+1)) w ≤ ones m (2*(w+1)) := by
    rw [show 2*(w+1) = w+1+(w+1) by omega,ones_add]
    exact Nat.add_le_add (ones_mono _ (by omega)) (ones_mono _ (by omega))
  obtain ⟨D,u,v⟩ := q
  refine ⟨B,?_,D,u.trans c,v⟩
  rw [show 2*w+1 = w+1+w by omega,List.take_add,List.take_succ_eq_append_getElem idx]
  exact r

theorem Series.stack (w n : ℕ) (y z : ℤ) (hy : y = 0 ∨ y = 1)
    (h : Series a m) (l : a.length = 2*(w+1)*(n+1)) :
    ∃ b r v B, a = b ++ [r] ∧ Stack b (pt 0 y z) v B ∧
      Near (wall w z n) B (ones m a.length) := by
  induction n generalizing a m y z with
  | zero =>
    have b : a.length = 2*(w+1) := by simpa using l
    obtain ⟨B,u,v⟩ := h.pair w b.ge y z hy
    rw [b,wall]
    refine ⟨_,a[2*w+1]'(by omega),_,_,?_,u,v⟩
    rw [← List.take_succ_eq_append_getElem (by omega : 2*w+1 < a.length),
      show 2*w+1+1 = a.length by omega,List.take_length]
  | succ n ih =>
    rw [Nat.mul_succ] at l
    have first : 2*(w+1) ≤ a.length := by omega
    obtain ⟨B,p,q⟩ := h.pair w first y z hy
    obtain ⟨b,r,v,C,e,g,c⟩ := ih (1-y) (z+1) (by omega) (h.drop _ first)
      (by rw [List.length_drop]; omega)
    have idx : 2*w+1 < a.length := by omega
    have join : Joinable (pt 0 (1-y) z) (pt 0 (1-y) (z+1)) := ⟨rfl,rfl,.inl rfl⟩
    have u := p.append g join a[2*w+1]
    rw [wall]
    refine ⟨_,r,v,_,?_,u,q.join c ?_⟩
    · rw [← List.take_succ_eq_append_getElem idx,show 2*w+1+1 = 2*(w+1) by omega,
        List.append_assoc,← e,List.take_append_drop]
    rw [← ones_add,List.length_drop,Nat.add_sub_of_le first]

end HP3D.Lower
