module

public import FccHP.Recovery

/-! Word-side specification of a packet occurrence. A strand has a
single or an excursion at each section. One through join across
each cut suffices, even when the two adjacent blocks are triples. -/
@[expose] public section
namespace FccHP.Alphabet

structure Strand {w : Word} {q k M : ℕ} (L : Alphabet q k M)
    (tag : ℕ → Tag q) (h : ℕ) (U : ℕ → Idx w → Prop) : Prop where
  row : ∀ s, s < h →
    (∃ x, Center x ∧ ∀ y, U s y ↔ y = x) ∨
    (∃ l r A B C, r < h ∧ L.Excursion tag l r A B C ∧ l ≤ s ∧ s ≤ r ∧
      ∀ y, U s y ↔ y = A s ∨ y = B s ∨ y = C s)
  bridge : ∀ s, s+1 < h → ∃ x y, U s x ∧ U (s+1) y ∧
    L.Connects x (tag s) y (tag (s+1)).flip

theorem Strand.center {w : Word} {q k M h s : ℕ} {L : Alphabet q k M}
    {tag : ℕ → Tag q} {U : ℕ → Idx w → Prop} {x : Idx w}
    (u : L.Strand tag h U) (lt : s < h) (mem : U s x) : Center x := by
  rcases u.row s lt with ⟨y,mid,one⟩|⟨l,r,A,B,C,_,ex,lo,hi,three⟩
  · rwa [(one x).mp mem]
  · rcases (three x).mp mem with rfl|rfl|rfl
    · exact ex.first.mid s lo hi
    · exact ex.second.mid s lo hi
    · exact ex.third.mid s lo hi

end FccHP.Alphabet

namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T} {s a b l r m : ℕ}
  {i j i' j' : ℤ} {x y : Idx w} {A B C : ℕ → Idx w}
  {U V W : ℕ → Idx w → Prop}

def Occupies (f : Fold w) (v : Site) (P : ℕ → f.Post L R T)
    (U : ℕ → Idx w → Prop) (s : ℕ) (i : ℤ) :=
  ∃ x, U s x ∧ f.pos x = onRow (f.pos (P s).i) v i

def Hits (f : Fold w) (v : Site) (P : ℕ → f.Post L R T)
    (U : ℕ → Idx w → Prop) (s b : ℕ) :=
  ∃ i, Small b i ∧ f.Occupies v P U s i

structure Solid (f : Fold w) (v : Site) (P : ℕ → f.Post L R T)
    (U : ℕ → Idx w → Prop) (s b : ℕ) : Prop where
  covers : ∀ x, U s x → ∃ i, f.Seat v P s b x i
  shape : ∃ c : ℤ, ∃ d : ℕ, d ≤ 1 ∧ ∀ i, f.Occupies v P U s i ↔ Small d (i-c)

theorem Seat.hit (u : f.Seat v P s b x i) (mem : U s x) : f.Hits v P U s b :=
  ⟨i,u.bound,x,mem,u.site⟩

theorem Hits.enlarge (hit : f.Hits v P U s b) (le : b ≤ m) : f.Hits v P U s m := by
  obtain ⟨i,bound,mem⟩ := hit
  unfold Small at bound
  exact ⟨i,by unfold Small; omega,mem⟩

theorem Solid.enlarge (u : f.Solid v P U s b) (le : b ≤ m) : f.Solid v P U s m := by
  refine ⟨?_,u.shape⟩
  intro x mem
  obtain ⟨_,seat⟩ := u.covers x mem
  exact ⟨_,seat.enlarge le⟩

end FccHP.Fold
