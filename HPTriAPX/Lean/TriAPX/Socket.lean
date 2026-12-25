module
public import TriAPX.StripPath

/-! A strip visit, including the P sockets, has precisely the letters
at its position in the global word, in either reading. -/
@[expose] public section
namespace TriAPX.Triples
open Finset
variable {α : Type} [Fintype α] (B : Triples α)

def offset (a : α) := B.spelling.pad+B.pos a-1

omit [Fintype α] in
theorem offset_eq (a : α) : B.offset a + 1 = B.spelling.pad+B.pos a := by
  have t : 0 < B.spelling.pad := by unfold Spelling.pad; omega
  unfold offset
  omega

def socket (a : α) (i : ℤ) (_lo : 0 ≤ i) (hi : i ≤ Strip.steps (B.tag a)) : Idx B.word :=
  ⟨B.offset a+i.toNat,by
    have e := B.offset_eq a
    have t := B.stop a
    have s : B.spelling.s = B.s := rfl
    have p : 0 < B.spelling.pad := by unfold Spelling.pad; omega
    unfold Strip.steps at hi
    rw [B.spelling.length,Spelling.width]
    omega⟩

theorem socket_h (a : α) (i : ℤ) (lo : 0 ≤ i) (hi : i ≤ Strip.steps (B.tag a)) :
    B.socket a i lo hi ∈ hs B.word ↔ Strip.ink (B.tag a) i := by
  have t := B.offset_eq a
  rw [B.spelling.hit]
  unfold Strip.steps at hi
  unfold Strip.ink
  constructor
  · rintro ⟨⟨b,k⟩,j,h,e⟩
    change j ≤ 2*B.label (b,k) at h
    change B.offset a+i.toNat = B.spelling.pad+B.startAt (b,k)+2*j at e
    by_cases eq : a = b
    · subst b
      fin_cases k <;> simp [label,startAt] at e h <;> omega
    have := B.rangeAt (b,k)
    have := B.apart a b eq
    simp only at *
    omega
  rintro (e|⟨u,v,w⟩|e)
  · exact ⟨(a,0),0,Nat.zero_le _,by
      change B.offset a+i.toNat = B.spelling.pad+B.startAt (a,0)+2*0
      simp [startAt]
      omega⟩
  · refine ⟨(a,1),(i.toNat-4)/2,?_,?_⟩
    · change _ ≤ 2*B.tag a
      omega
    change B.offset a+i.toNat = B.spelling.pad+B.startAt (a,1)+2*((i.toNat-4)/2)
    simp [startAt]
    omega
  exact ⟨(a,2),0,Nat.zero_le _,by
    change B.offset a+i.toNat = B.spelling.pad+B.startAt (a,2)+2*0
    simp [startAt]
    omega⟩

end TriAPX.Triples
