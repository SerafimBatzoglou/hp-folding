module
public import TriAPX.EightSize

/-! A reversed occurrence uses the same identifiers and labels. Its
first H is the reflection of the former last H. -/
@[expose] public section
namespace TriAPX.Triples
variable {α : Type} (B : Triples α)

def mirror : Triples α where
  s := B.s
  pos a := B.s-(B.pos a + 4*B.tag a + 6)
  tag := B.tag
  positive := B.positive
  stop a := by have := B.stop a; omega
  apart a b n := by
    have := B.stop a
    have := B.stop b
    have := B.apart a b n
    omega

def reverseInsert : B.Insert B.mirror where
  start := 0
  rev := true
  key := id
  room := by change 0+B.s ≤ B.s; omega
  tag _ := rfl
  place a := by
    have := B.stop a
    simp only [id,mirror,ite_true]
    omega

variable [Fintype α]

theorem mirror_index (i : Idx B.word) (j : Idx B.mirror.word)
    (eq : i.val+j.val+1 = B.word.length) :
    i ∈ hs B.word ↔ j ∈ hs B.mirror.word := by
  have m : B.mirror.spelling.pad = B.spelling.pad := rfl
  have s : B.spelling.s = B.s := rfl
  have len := B.spelling.length
  unfold Spelling.width at len
  rw [s] at len
  have total := eq.trans len
  rw [B.spelling.hit,B.mirror.spelling.hit]
  have flip (a : α) (t : Fin 3) (u : ℕ) (h : u ≤ 2*B.label (a,t)) :
      B.spelling.base (a,t) + 2*u +
      (B.mirror.spelling.base (a,⟨2-t.val,by omega⟩) + 2*(2*B.label (a,t)-u)) =
      B.spelling.pad+B.s+B.spelling.pad := by
    have := B.stop a
    change B.spelling.pad + B.startAt (a,t) + 2*u + (B.mirror.spelling.pad +
      B.mirror.startAt (a,⟨2-t.val,by omega⟩) + 2*(2*B.label (a,t)-u)) = _
    rw [m]
    fin_cases t <;> simp [startAt,label,mirror] at h ⊢ <;> omega
  constructor
  · rintro ⟨⟨a,t⟩,u,h,v⟩
    have w := flip a t u h
    rw [v] at total
    refine ⟨(a,⟨2-t.val,by omega⟩),2*B.label (a,t)-u,?_,by omega⟩
    change _ ≤ 2*B.mirror.label _
    fin_cases t <;> simp [label,mirror]
  rintro ⟨⟨a,t⟩,u,h,v⟩
  rw [v] at total
  let t' : Fin 3 := ⟨2-t.val,by omega⟩
  have r : (⟨2-t'.val,by omega⟩ : Fin 3) = t := Fin.ext (by simp [t']; omega)
  have h' : u ≤ 2*B.label (a,t') := by
    change u ≤ 2*B.mirror.label (a,t) at h
    fin_cases t <;> simp [label,t',mirror] at h ⊢ <;> omega
  have w := flip a t' (2*B.label (a,t')-u) (by omega)
  rw [r,Nat.sub_sub_self h'] at w
  exact ⟨(a,t'),2*B.label (a,t')-u,show _ ≤ 2*B.label (a,t') by omega,by omega⟩

theorem mirror_word : B.mirror.word = B.word.reverse := by
  apply List.ext_getElem
  · rw [List.length_reverse,B.mirror.spelling.length,B.spelling.length]
    rfl
  intro i l r
  rw [List.getElem_reverse]
  rw [List.length_reverse] at r
  have u := B.mirror_index ⟨B.word.length-1-i,by omega⟩ ⟨i,l⟩ (by simp only; omega)
  rw [mem_hs,mem_hs] at u
  have eq (a b : Letter) (e : b = .H ↔ a = .H) : a = b := by
    cases a <;> cases b <;> simp_all
  exact eq _ _ u

end TriAPX.Triples
