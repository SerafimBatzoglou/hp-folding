module

public import HP3D.StripSixBook

/-! A row for the refined estimate. Its first zero to three flags may be unknown. All later interior flags are checked exactly. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Refined
open Six

def bits : ℕ → ℕ → Flags
  | 0, _ => []
  | n+1, x => x.testBit 0 :: bits n (x/2)

def options : ℕ → Flags → List Flags
  | 0, f => [f]
  | _+1, [] => [[]]
  | w+1, _::t =>
    let a := options w t
    a.map (false :: ·) ++ a.map (true :: ·)

def pack : Flags → ℕ
  | [] => 0
  | b::t => 2*pack t + if b then 1 else 0

theorem unpack (f : Flags) : bits f.length (pack f)=f := by
  induction f with
  | nil => rfl
  | cons b f ih =>
    rw [List.length_cons,pack,bits,Nat.testBit_zero]
    rw [show (2*pack f + if b then 1 else 0)/2=pack f by split <;> omega,ih]
    cases b <;> simp

def Agree (w : ℕ) (f g : Flags) := f.length=g.length ∧ f.drop w=g.drop w

variable {w : ℕ} {f g : Flags}

theorem Agree.test (h : Agree w f g) : f ∈ options w g := by
  induction w generalizing f g with
  | zero =>
    simp only [Agree,List.drop_zero] at h
    simp [options,h.2]
  | succ w ih =>
    cases f with
    | nil =>
      have : g=[] := by simpa using h.1.symm
      simp [this,options]
    | cons x f =>
      cases g with
      | nil => simp [Agree] at h
      | cons y g =>
        have q : Agree w f g := ⟨Nat.succ.inj h.1,h.2⟩
        rw [options]
        cases x
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih q,rfl⟩)
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih q,rfl⟩)

theorem Agree.take (h : Agree w f g) (k : ℕ) : Agree w (f.take k) (g.take k) := by
  unfold Agree
  rw [List.length_take,List.length_take,h.1,List.drop_take,List.drop_take,h.2]
  exact ⟨rfl,rfl⟩

theorem Agree.drop (h : Agree w f g) (k : ℕ) : Agree (w-k) (f.drop k) (g.drop k) := by
  refine ⟨by simp [h.1],?_⟩
  rw [List.drop_drop,List.drop_drop]
  have q := congrArg (List.drop (k-w)) h.2
  rw [List.drop_drop,List.drop_drop,show w+(k-w) = k+(w-k) by omega] at q
  exact q

def decode (x : ℕ) : Step :=
  ⟨x%2048,x/2048%32,x/65536%33554432,x/2199023255552%4,x/8796093022208%128,
    x/1125899906842624%2048⟩

def ok (s : Step) :=
  s.legal && decide ((entry s.i).count=s.n) &&
    (options (s.mask%4) (bits s.n (s.mask/4))).all fun t =>
      (table s.i).any fun d => allows d t

def matchesRow (s : Step) (w : ℕ) (f : Flags) :=
  decide (s.mask%4=w ∧ s.mask/4=pack f)

theorem access {s : Step} (p : ok s) (e : matchesRow s w g) (l : g.length=s.n)
    (h : Agree w f g) : available s.i f 0 := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at p
  rw [matchesRow,decide_eq_true_eq] at e
  have q := p.2
  rw [e.1,e.2,← l,unpack] at q
  obtain ⟨d,m,u⟩ := List.any_eq_true.mp (List.all_eq_true.mp q f h.test)
  refine ⟨d,m,?_⟩
  rw [p.1.2,← l,← h.1]
  exact Six.quoted u

end Detour.Library.Refined

end HP3D.Profile.Runs.Strip
