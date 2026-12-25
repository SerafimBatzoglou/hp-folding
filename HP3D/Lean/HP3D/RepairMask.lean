module

public import HP3D.ElbowRow

/-! Reserve one slot for each unmatched long before using the
two-gap rule. At the right end in chain order keep the full
two-slot exterior detour. -/
@[expose] public section
namespace HP3D.Lower

def asking (n m i : ℕ) := m.testBit i && decide (i+1 < n)

/-- An auxiliary list for allocating slots, never used as the
physical sequence. -/
def requests (a : Gaps) (m : ℕ) : Gaps :=
  List.ofFn fun i : Fin a.length => if asking a.length m i.val then 1 else a[i.val]

variable {a : Gaps} {m n i s : ℕ}

@[simp] theorem requests_len : (requests a m).length = a.length := List.length_ofFn

theorem requests_get (l : i < (requests a m).length) :
    (requests a m)[i] = if asking a.length m i then 1 else a[i]'(requests_len ▸ l) := by
  simp only [requests,List.getElem_ofFn]

structure Ready (a : Gaps) (m : ℕ) : Prop where
  slots : FitsRow (requests a m)
  long : ∀ i (l : i < a.length), m.testBit i = true → 2 ≤ a[i]
  next : ∀ i (l : i+1 < a.length), m.testBit i = true → 0 < a[i+1]

theorem scan_ready (h : s+n ≤ a.length) :
    Ready (Profile.segment a s n) (Scan.word a (Scan.left a) >>> s) := by
  let b := Profile.segment a s n
  let e := Scan.left a
  let t := Scan.word a e >>> s
  have hp : Scan.Matching a e := Scan.left_ok a
  have len : b.length = n := Profile.size h
  have get (i : ℕ) (l : i < b.length) : b[i] = Scan.gap a (s+i) := by
    simp only [b,Profile.segment,List.getElem_take,List.getElem_drop,Scan.gap,
      List.getElem?_eq_getElem (show s+i < a.length by omega)]
    rfl
  have read (i : ℕ) (l : i < b.length) : t.testBit i = Scan.miss a e (s+i) := by
    rw [show t = Scan.word a e >>> s from rfl,Nat.testBit_shiftRight,Scan.word,
      Scan.bit_eq _ (by omega)]
  have missed (i : ℕ) (l : i < b.length) (k : t.testBit i) :
      2 ≤ b[i] ∧ Scan.used e (s+i) = false := by
    rw [read i l,Scan.miss,Bool.and_eq_true,decide_eq_true_eq] at k
    rw [get]; simpa using k
  change Ready b t
  refine ⟨?_,fun i l p => (missed i l p).1,?_⟩
  · let p := fun i => Scan.mate e (s+i) - s
    have partner (i : ℕ) (hi : i < (requests b t).length) (left : 0 < i)
        (right : i+1 < (requests b t).length) (u : 2 ≤ (requests b t)[i]) :
        Scan.used e (s+i) ∧ (p i+1 = i ∨ p i = i+1) ∧ (requests b t)[p i]? = some 0 := by
      rw [requests_len] at right
      rw [requests_get] at u
      have good : i < b.length := by omega
      have g : 2 ≤ Scan.gap a (s+i) := by rw [← get i good]; split at u <;> omega
      have used : Scan.used e (s+i) = true := by
        by_contra! q
        simp [asking,read i good,Scan.miss,g,q,right] at u
      obtain ⟨v,_,z⟩ := hp.partner used
      change Scan.mate e (s+i) + 1 = s+i ∨ Scan.mate e (s+i) = s+i+1 at v
      have adj : p i+1 = i ∨ p i = i+1 := by unfold p; omega
      have eq : s+p i = Scan.mate e (s+i) := by unfold p; omega
      have l : p i < b.length := by omega
      have zero : b[p i] = 0 := by rw [get,eq]; omega
      refine ⟨used,adj,?_⟩
      rw [List.getElem?_eq_getElem (by rw [requests_len]; exact l),requests_get,zero]
      have f : t.testBit (p i) = false := by
        cases w : t.testBit (p i)
        · rfl
        have := (missed _ l w).1
        omega
      simp [asking,f]
    apply Interior.fits (b:=p)
    refine ⟨fun j l r d z => (partner j l r d z).2,?_⟩
    intro i l r d g j k w v u eq
    have hi := hp.partner (partner i l r d g).1
    have hj := hp.partner (partner j k w v u).1
    change Scan.mate e (s+i)-s = Scan.mate e (s+j)-s at eq
    have same : Scan.mate e (s+i) = Scan.mate e (s+j) := by
      have a1 := hi.1
      have a2 := hj.1
      omega
    have r1 := hi.2.1
    rw [same,hj.2.1] at r1
    omega
  intro i l u
  obtain ⟨v,g⟩ := missed i (by omega) u
  rw [get] at v ⊢
  by_contra! q
  have f : Scan.legal a (s+i) := .inr ⟨v,by rw [add_assoc]; omega⟩
  have k := (Scan.cover _ _ f).1
  rw [k] at g
  contradiction

end HP3D.Lower
