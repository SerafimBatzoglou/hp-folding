module

public import CubicHP.Frontiers.Keys

/-! Reassemble segment witnesses in the original parity and direction
coordinates. The high row is fixed over the entire word. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier

inductive Band where
  | small
  | middle
  | last

def Band.large : Band → Bool
  | .small => false
  | _ => true

def Band.factor : Band → ℕ
  | .small => 233
  | .middle => 216
  | .last => 24

def Band.high : Band → ℕ
  | .small => 30
  | .middle => 27
  | .last => 3

def Band.low : Band → ℕ
  | .last => 6
  | _ => 30

def menu (large high back : Bool) : Menu :=
  Packed.unpack (if back then Packed.Data.key1 else Packed.Data.key0)
    (Packed.Data.book large high)

def model (b : Band) (firstHigh : Bool) : Config :=
  ⟨⟨menu b.large firstHigh false, menu b.large firstHigh true,
    menu b.large (!firstHigh) false, menu b.large (!firstHigh) true⟩,
    b.factor,if firstHigh then b.high else b.low,if firstHigh then b.low else b.high⟩

def Six : Prop := ∀ b h d zs, (model b h).Bound d zs

structure Segment where
  rev : Bool
  hist : ℕ
  runs : List Pair

namespace Segment

def price (s : Segment) := charge s.hist s.runs

/-- A reversed segment has the other parity first and reads both rows
in the opposite direction. The menu and its input must change together. -/
def Claim (s : Segment) (large high parity dir : Bool) (n : ℕ) : Prop :=
  let w := streams s.hist s.runs
  let back := if s.rev then !dir else dir
  Earn (menu large high back)
    (if parity = s.rev then (if back then w.b else w.a) else (if back then w.d else w.c)) n

end Segment

inductive Combined (l h i j : Bool) : List Segment → ℕ → Prop
  | nil : Combined l h i j [] 0
  | cons {s : Segment} {ss m n} : s.Claim l h i j m → Combined l h i j ss n →
      Combined l h i j (s::ss) (m+n)

def Four (l i : Bool) (v : Quad ℕ) (f : Bool → Bool → Bool → Bool → ℕ → Prop) :=
  f l true i false v.a ∧ f l true i true v.b ∧
    f l false (!i) false v.c ∧ f l false (!i) true v.d

def Band.credit (b : Band) (v : Quad ℕ) :=
  b.high * (v.a+v.b) + b.low * (v.c+v.d)

theorem Six.one (h : Six) (b : Band) (i : Bool) (s : Segment) :
    ∃ v, Four b.large i v s.Claim ∧ b.factor*s.price ≤ 12*b.factor + b.credit v := by
  obtain ⟨rev,d,zs⟩ := s
  obtain ⟨v,⟨p,q,r,t⟩,pay⟩ := h b (decide (i = rev)) d zs
  cases rev <;> cases i
  case' false.false => refine ⟨v,⟨p,q,r,t⟩,?_⟩
  case' false.true => refine ⟨⟨v.c,v.d,v.a,v.b⟩,⟨r,t,p,q⟩,?_⟩
  case' true.false => refine ⟨⟨v.d,v.c,v.b,v.a⟩,⟨t,r,q,p⟩,?_⟩
  case' true.true => refine ⟨⟨v.b,v.a,v.d,v.c⟩,⟨q,p,t,r⟩,?_⟩
  all_goals
    simp [model,Config.value,points] at pay
    simp only [Segment.price,Band.credit]
    apply Int.ofNat_le.mp
    push_cast
    linarith only [pay]

def total (ss : List Segment) := (ss.map Segment.price).sum

def Quad.add (v w : Quad ℕ) : Quad ℕ := ⟨v.a+w.a,v.b+w.b,v.c+w.c,v.d+w.d⟩

theorem Six.many (h : Six) (b : Band) (i : Bool) (ss : List Segment) :
    ∃ v, Four b.large i v (fun l e x j => Combined l e x j ss) ∧
      b.factor*total ss ≤ (12*ss.length)*b.factor + b.credit v := by
  induction ss with
  | nil =>
    refine ⟨⟨0,0,0,0⟩,⟨.nil,.nil,.nil,.nil⟩,?_⟩
    simp [total]
  | cons s ss ih =>
    obtain ⟨v,⟨p,q,r,t⟩,a⟩ := h.one b i s
    obtain ⟨w,⟨d,e,f,g⟩,c⟩ := ih
    refine ⟨v.add w,⟨.cons p d,.cons q e,.cons r f,.cons t g⟩,?_⟩
    rw [show total (s::ss) = s.price + total ss by simp [total],List.length_cons]
    simp only [Band.credit,Quad.add] at a c ⊢
    linarith only [a,c]

end CubicHP.Ratio.Frontier
