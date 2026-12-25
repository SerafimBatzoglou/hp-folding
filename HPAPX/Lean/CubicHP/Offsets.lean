module

public import CubicHP.Motion
public import CubicHP.Links

/-! Identify word passages at the exact offsets emitted by the compiler. -/
@[expose] public section
namespace CubicHP
open Letter
variable {w : Word}

/-- An H endpoint with a backbone neighbor that is a triple middle. -/
def Tip (i : Idx w) := ∃ k, Along i k ∧ Middle k

theorem Reading.tip {i j : Idx w} {d : ℕ} (p : Reading i d j) : Tip j := by
  induction p with
  | arrive _ a m => exact ⟨_,a,m⟩
  | dimer _ _ _ _ ih => exact ih

theorem Bridge.ends {i p q r j : Idx w} (b : Bridge i p q r j) : Terminal i ∧ Terminal j :=
  ⟨⟨b.start,p,b.ip,b.pP⟩,⟨b.stop,r,along_symm b.rj,b.rP⟩⟩

theorem Reading.turnAround {i j k z : Idx w} {d e : ℕ} (p : Reading i d z)
    (ij : Along i j) (t : Terminal j) (acc : Reading j e k) :
    Reading z (e+1+d) k := by
  induction p generalizing j e with
  | arrive b _ _ => exact .dimer b.rev ij t acc
  | dimer b a _ _ ih =>
    have h := ih (along_symm a) b.ends.2 (.dimer b.rev ij t acc)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem Reading.reverse {i j : Idx w} {d : ℕ} (p : Reading i d j) (h : Tip i) :
    Reading j d i := by
  obtain ⟨m,a,b⟩ := h
  cases p with
  | arrive g _ _ => exact .arrive g.rev a b
  | dimer g u _ rest =>
    have q := rest.turnAround (along_symm u) g.ends.2 (.arrive g.rev a b)
    rw [Nat.add_comm] at q
    exact q

namespace Spell

def PassageAt (w : Word) (i d : ℕ) :=
  ∃ v, w.drop i = H::P::P::dimers d (P::H::H::H::v)

theorem hot_drop (w : Word) (i k : ℕ) : Hot (w.drop i) k ↔ Hot w (i+k) := by
  simp only [Hot,List.getElem?_drop]

variable {i d : ℕ}

theorem PassageAt.link (h : PassageAt w i d) : Link w i (i+4) := by
  obtain ⟨v,e⟩ := h
  unfold Link
  rw [← hot_drop w i 4,← hot_drop w i 1,← hot_drop w i 2,← hot_drop w i 3]
  have u : Hot w i := by simpa only [hot_drop,Nat.add_zero] using
    (show Hot (w.drop i) 0 by rw [e]; simp)
  cases d <;> simp [e,dimers,u]

theorem middle_of_three {x : ℕ} (a : Hot w x) (b : Hot w (x+1)) (c : Hot w (x+2)) :
    ∃ j : Idx w, j.val = x+1 ∧ Middle j := by
  refine ⟨⟨x+1,index_of_hot b⟩,rfl,(hot_val _).mp b,?_⟩
  intro i adj
  rw [← hot_val]
  have ne : i.val = x ∨ i.val = x+2 := by
    unfold Along at adj
    dsimp at adj
    omega
  rcases ne with e|e
  · rwa [e]
  · rwa [e]

theorem PassageAt.read (h : PassageAt w i d) :
    ∃ a j : Idx w, a.val = i ∧ j.val = i+4+5*d ∧ Reading a d j := by
  induction d generalizing i with
  | zero =>
    obtain ⟨a,p,q,r,j,ea,ej,_,_,b⟩ := h.link.bridge (by omega)
    obtain ⟨v,e⟩ := h
    have h5 : Hot w (i+5) := by rw [← hot_drop w i 5,e]; simp [dimers]
    have h6 : Hot w (i+6) := by rw [← hot_drop w i 6,e]; simp [dimers]
    obtain ⟨k,ek,m⟩ := middle_of_three ((hot_val j).mpr b.stop)
      (by rw [ej]; exact h5) (by rw [ej]; exact h6)
    exact ⟨a,j,ea,ej,.arrive b (Or.inl ek.symm) m⟩
  | succ d ih =>
    obtain ⟨a,p,q,r,j,ea,ej,_,_,b⟩ := h.link.bridge (by omega)
    obtain ⟨v,e⟩ := h
    have h' : PassageAt w (i+5) d := by
      refine ⟨v,?_⟩
      rw [← List.drop_drop,e]
      rfl
    obtain ⟨k,z,ek,ez,tail⟩ := ih h'
    obtain ⟨k',l,_,_,_,ek',_,el,_,b'⟩ := h'.link.bridge (by omega)
    have term : Terminal k := (Fin.ext (ek'.trans ek.symm)) ▸ b'.ends.1
    exact ⟨a,z,ea,by omega,.dimer b (Or.inl (by omega)) term tail⟩

end Spell
end CubicHP
