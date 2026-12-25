module

public import HP3D.StripBurstPast

/-! Row recognition and suffix agreement using numerical tapes only, with exact list semantics. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

structure Tape where
  n : ℕ
  v : ℕ

def Tape.flags (a : Tape) := word a.n a.v

def Tape.follows (a : Tape) (x : Bool) (b : Tape) :=
  decide (b.n ≤ a.n+1 ∧ ((a.v%2^a.n)*2+bitOf x)%2^b.n=b.v)

def Sheet.recognize (s : Sheet) (a : Tape) :=
  let v := a.v%2^s.n
  decide (s.n ≤ a.n ∧ v%2^s.shift=0) && s.bits.testBit (v/2^s.shift)

variable {a b : Tape} {x : Bool} {s : Sheet} {i : Shape}

theorem Tape.suffix (h : a.follows x b) : ∃ l, a.flags++[x]=l++b.flags := by
  simp only [follows,decide_eq_true_eq] at h
  obtain ⟨l,u,e,m,f⟩ := suffix_code (a:=a.flags++[x]) (n:=b.n)
    (by simpa only [List.length_append,flags,size_word,List.length_singleton] using h.1)
  rw [code_tail,flags,read_word] at f
  have w : u=b.flags := by
    apply code_inj (m.trans (size_word b.n b.v).symm)
    rw [read_word,← h.2,Nat.mod_mod]
    exact f
  exact ⟨l,by rw [← w];exact e⟩

theorem Sheet.matching (p : s.n=i.n) (q : s.shift=i.shift) (r : s.bits=i.bits)
    (h : s.recognize a) : ∃ u, (∃ b, a.flags=b++u) ∧ i.fits u := by
  simp only [recognize,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨b,u,e,m,f⟩ := suffix_code (a:=a.flags) (n:=s.n)
    (by rw [Tape.flags,size_word];exact h.1.1)
  rw [Tape.flags,read_word,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h.1.1)] at f
  refine ⟨u,⟨b,e⟩,?_⟩
  simp only [Shape.fits,Bool.and_eq_true,decide_eq_true_eq,m,f,← p,← q,← r]
  exact ⟨⟨trivial,h.1.2⟩,h.2⟩

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
