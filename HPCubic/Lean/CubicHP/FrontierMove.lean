module

public import CubicHP.CutScore

/-! Semantic proof of the row-map reduction. A future tiling can
complete at most one rule begun before the present boundary. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier

abbrev Stream := List ℕ
abbrev Rule := List ℕ × ℕ
abbrev Menu := List Rule

/-- Letter membership is stored in a bit mask. The match consumes
exactly the given initial masks and leaves the suffix v. -/
def Reads : List ℕ → Stream → Stream → Prop
  | [], w, v => w = v
  | _::_, [], _ => False
  | m::ms, x::xs, v => m.testBit x = true ∧ Reads ms xs v

/-- A tiling pays a natural score. A zero-score ordinary interval
may always be used in place of a rule. -/
inductive Earn (g : Menu) : Stream → ℕ → Prop
  | nil : Earn g [] 0
  | skip {w n} (x : ℕ) : Earn g w n → Earn g (x::w) n
  | take {w v n} {r : Rule} : r ∈ g → Reads r.1 w v → Earn g v n → Earn g w (r.2+n)

/-- At most one incomplete rule may be used, before any other tile. -/
inductive Use (g p : Menu) (w : Stream) : ℕ → Prop
  | fresh {n} : Earn g w n → Use g p w n
  | carry {v n} {r : Rule} : r ∈ p → Reads r.1 w v → Earn g v n → Use g p w (r.2+n)

/-- Credit may be negative when the chosen successor has stronger
pending offers. The same credit must work for every future input. -/
def Move (g p : Menu) (u : Stream) (q : Menu) (c : ℤ) :=
  ∀ {w t}, Use g q w t → ∃ s, Use g p (u++w) s ∧ (t:ℤ)+c ≤ s

variable {g p q r : Menu} {m u v w : Stream} {s t x : ℕ} {c d : ℤ}

theorem Earn.ignore (a : Reads m w v) (b : Earn g v s) : Earn g w s := by
  induction m generalizing w with
  | nil => rw [Reads] at a; exact a.symm ▸ b
  | cons _ _ ih =>
    cases w with
    | nil => exact False.elim a
    | cons x xs => exact .skip x (ih a.2)

theorem Use.start (a : Use g [] w s) : Earn g w s := by
  cases a with
  | fresh b => exact b
  | carry b _ _ => simp at b

theorem Use.both {z : Rule} (e : z ∈ p++g) (l : Reads z.1 w v) (b : Earn g v s) :
    Use g p w (z.2+s) := by
  rcases List.mem_append.mp e with h|h
  · exact .carry h l b
  exact .fresh (.take h l b)

namespace Move

theorem refl (g p : Menu) : Move g p [] p 0 :=
  fun {_ t} a => ⟨t,a,by omega⟩

theorem append (a : Move g p u q c) (b : Move g q v r d) :
    Move g p (u++v) r (c+d) := by
  intro w t z
  obtain ⟨k,l,h⟩ := b z
  obtain ⟨j,m,e⟩ := a l
  exact ⟨j,by rwa [List.append_assoc],by omega⟩

/-- Only the largest missing amount on a single suffix is needed. -/
theorem adjust (a : Move g p u q c) (loss : ℕ)
    (h : ∀ y ∈ r, y.2 ≤ loss ∨ ∃ z ∈ q, z.1 = y.1 ∧ y.2 ≤ z.2+loss) :
    Move g p u r (c-loss) := by
  intro w t b
  have e : ∃ m, Use g q w m ∧ t ≤ m+loss := by
    cases b with
    | fresh f => exact ⟨_,.fresh f,by omega⟩
    | @carry v n y f l k =>
      rcases h y f with short|⟨z,j,i,t⟩
      · exact ⟨_,.fresh (k.ignore l),by omega⟩
      exact ⟨_,.carry j (i.symm ▸ l) k,by omega⟩
  obtain ⟨m,f,l⟩ := e
  obtain ⟨s,j,i⟩ := a f
  exact ⟨s,j,by omega⟩

end Move

def Source (pool : Menu) (x : ℕ) (m : Stream) (c : ℤ) :=
  c ≤ 0 ∨ ∃ z ∈ pool, ∃ k, z.1 = k::m ∧ k.testBit x = true ∧ c ≤ z.2

theorem Source.use (a : Source (p++g) x m c)
    (l : Reads m w v) (f : Earn g v s) :
    ∃ j, Use g p (x::w) j ∧ c+s ≤ j := by
  rcases a with short|⟨z,h,k,e,b,r⟩
  · exact ⟨_,.fresh (.skip x (f.ignore l)),by omega⟩
  have d : Reads z.1 (x::w) v := by rw [e,Reads]; exact ⟨b,l⟩
  exact ⟨_,Use.both h d f,by omega⟩

theorem advance (done : Source (p++g) x [] c)
    (live : ∀ y ∈ q, Source (p++g) x y.1 (y.2+c)) : Move g p [x] q c := by
  intro w t b
  cases b with
  | fresh f =>
    obtain ⟨s,d,r⟩ := done.use (show Reads [] w w from rfl) f
    exact ⟨s,d,by omega⟩
  | carry h l k =>
    obtain ⟨s,d,r⟩ := (live _ h).use l k
    exact ⟨s,d,by omega⟩

end CubicHP.Ratio.Frontier
