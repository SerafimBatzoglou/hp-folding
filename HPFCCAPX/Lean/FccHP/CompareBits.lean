module

public import FccHP.BitTests

/-! The two-neighbor argument for entire packets. The two outer
occurrences are chosen only once, using the first bit. -/
@[expose] public section
namespace FccHP.Seven

abbrev Bits (n : ℕ) := Fin n → Bool

structure Outer (n : ℕ) where
  isAB : Bool
  first : Bits n
  second : Bits n

variable {n : ℕ} {O : Type} {label : O → Outer n} {a c : Bits n}
  {near : O → Prop} {paid : Fin n → Test → O → Prop}

def Outer.offers (o : Outer n) (z : Fin n) (t : Test) :=
  if o.isAB then left (o.first z) (o.second z) t else right (o.first z) (o.second z) t

def AtMostTwo (near : O → Prop) :=
  ∀ x y z, near x → near y → near z → x = y ∨ x = z ∨ y = z

def Supplied (a c : Bits n) (label : O → Outer n) (near : O → Prop)
    (paid : Fin n → Test → O → Prop) :=
  ∀ z t, ask (a z) (c z) t → ∃ o, near o ∧ (label o).offers z t ∧ paid z t o

structure Comparison (a c : Bits n) (label : O → Outer n)
    (paid : Fin n → Test → O → Prop) (l r : O) : Prop where
  ab : (label l).isAB = true
  bc : (label r).isAB = false
  sameA : a = (label l).first
  sameB : (label l).second = (label r).first
  sameC : c = (label r).second
  spentAB : ∀ z t, (label l).offers z t → paid z t l
  spentBC : ∀ z t, (label r).offers z t → paid z t r

theorem select (pos : 0 < n) (supply : Supplied a c label near paid) :
    ∃ l r : O, near l ∧ near r ∧ (label l).isAB = true ∧ (label r).isAB = false := by
  let z : Fin n := ⟨0,pos⟩
  obtain ⟨l,u,x,_⟩ := supply z (.A (a z)) rfl
  obtain ⟨r,v,y,_⟩ := supply z (.C (c z)) rfl
  refine ⟨l,r,u,v,?_,?_⟩
  · cases e : (label l).isAB <;> simp [Outer.offers,e,right] at x ⊢
  · cases e : (label r).isAB <;> simp [Outer.offers,e,left] at y ⊢

theorem recover_bits (pos : 0 < n) (limit : AtMostTwo near)
    (supply : Supplied a c label near paid) :
    ∃ l r : O, near l ∧ near r ∧ Comparison a c label paid l r := by
  obtain ⟨l,r,u,v,ab,bc⟩ := select pos supply
  have choices (z : Fin n) (t : Test) (need : ask (a z) (c z) t) :
      (left ((label l).first z) ((label l).second z) t ∧ paid z t l) ∨
      (right ((label r).first z) ((label r).second z) t ∧ paid z t r) := by
    obtain ⟨o,seen,offers,g⟩ := supply z t need
    rcases limit o l r seen u v with e|e|e
    · subst o; exact .inl ⟨by simpa [Outer.offers,ab] using offers,g⟩
    · subst o; exact .inr ⟨by simpa [Outer.offers,bc] using offers,g⟩
    · rw [e,bc] at ab; contradiction
  have bits (z : Fin n) := (compare_bits (a := a z) (c := c z)
    (x := (label l).first z) (b := (label l).second z)
    (y := (label r).first z) (z := (label r).second z)).mp
    (fun t g => (choices z t g).imp And.left And.left)
  have ea := funext fun z => (bits z).1
  have eb := funext fun z => (bits z).2.1
  have ec := funext fun z => (bits z).2.2
  refine ⟨l,r,u,v,ab,bc,ea,eb,ec,?_,?_⟩
  · intro z t offer
    simp only [Outer.offers,ab,← ea] at offer
    obtain ⟨need,no⟩ := (exclusive (a z) ((label l).second z) (c z) t).1 offer
    rw [eb,ec] at no
    exact ((choices z t need).resolve_right (fun h => no h.1)).2
  · intro z t offer
    simp only [Outer.offers,bc,Bool.false_eq_true,ite_false,← ec,← eb] at offer
    obtain ⟨need,no⟩ := (exclusive (a z) ((label l).second z) (c z) t).2 offer
    rw [ea] at no
    exact ((choices z t need).resolve_left (fun h => no h.1)).2

end FccHP.Seven
