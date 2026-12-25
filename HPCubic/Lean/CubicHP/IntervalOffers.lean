module

public import CubicHP.IntervalMatch

/-! Physical interval offers, expressed as lower bounds on prices.
A regular offer matches one actual interval per mask. Reset offers
end on the first short interval after the required prefix. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval
open Bands

def masks (k : ℕ) := Packed.tail Packed.Data.key0 k
def book := Packed.Data.book
def Short (a : ℕ) := a = 0 ∨ a = 1

inductive Reset : Stream → Prop
  | now {a} : Short a → Reset [a]
  | later {a s} : ¬Short a → Reset s → Reset (a::s)

inductive Offer (l h : Bool) : Stream → ℕ → Prop
  | fixed {k n s} : (k,n) ∈ book l h → regular (masks k) → Match (masks k) s → Offer l h s n
  | lead {a v} : a ∈ [4,5,15] → Reset v → Offer l h (a::v) (weightOf .u35 l h)
  | join (a : ℕ) {v} : Reset v → Offer l h (2::a::v) (weightOf .plain15 l h)
  | delay (a : ℕ) {b c v} : b ∈ [3,13] → ¬Short c → Reset v →
      Offer l h (a::b::c::v) (weightOf .u70 l h)
  | pad {a b} : a ∈ [3,13] → Short b → Offer l h [a,b] (weightOf .u70 l h)
  | padLong (b : ℕ) : Offer l h [10,2,b] (weightOf .plain15 l h)
  | padSeven {a} : a ∈ [7,17] → Offer l h [10,a,1] (weightOf .u70 l h)
  | across (b : ℕ) : Offer l h [2,0,2,b] (weightOf .plain15 l h)
  | spaced {a b} (c : ℕ) : a ∈ [3,13] → b ∈ [3,13] →
      Offer l h [a,10,b,c] (weightOf .u50 l h)

/-- A lower bound realized by concatenation of paid tiles and ordinary
intervals. This relation refers only to the uncompressed physical row. -/
inductive Can (l h : Bool) : Stream → ℕ → Prop
  | idle (s) : Can l h s 0
  | one {s n} : Offer l h s n → Can l h s n
  | add {s t n k} : Can l h s n → Can l h t k → Can l h (s++t) (n+k)
  | lower {s n k} : Can l h s n → k ≤ n → Can l h s k

variable {s t u v ms : Stream} {a x m n k : ℕ} {l h : Bool}

theorem Can.left (u : Stream) (p : Can l h s n) : Can l h (u++s) n := by
  simpa only [Nat.zero_add] using (Can.idle u).add p

theorem Can.right (v : Stream) (p : Can l h s n) : Can l h (s++v) n := p.add (.idle v)

theorem Can.wrap (u v : Stream) (p : Can l h s n) : Can l h (u++s++v) n := (p.left u).right v

theorem Can.regular (m : (k,n) ∈ book l h) (g : Interval.regular (masks k))
    (a : Opened (masks k) s) : Can l h s n := by
  obtain ⟨u,v,w,rfl,e⟩ := a.middle g
  exact Can.wrap _ _ (.one (.fixed m g e))

def AllRules (l h : Bool) :=
  ∀ k n, (k,n) ∈ book l h → ∀ s, Opened (masks k) s → Can l h s n

theorem Unpack.earns (ok : AllRules l h) (a : Unpack s t)
    (g : Earn (menu l h false) s n) : Can l h t n := by
  induction g generalizing t with
  | nil => cases a; exact .idle _
  | skip _ _ ih =>
    cases a with
    | cons _ b => exact (ih b).left _
  | @take w v j z m r _ ih =>
    change z ∈ (book l h).map (fun e => (masks e.1,e.2)) at m
    obtain ⟨⟨k,n⟩,b,rfl⟩ := List.mem_map.mp m
    obtain ⟨u,v,rfl,e,f⟩ := a.take r
    exact (ok k n b u e).add (ih f)

theorem Inside.earns (ok : AllRules l h) (a : Inside s t)
    (g : Earn (menu l h false) s n) : Can l h t n := by
  obtain ⟨u,b,v,rfl,e⟩ := a
  exact (e.earns ok g).wrap _ _

end CubicHP.Ratio.Frontier.Interval
