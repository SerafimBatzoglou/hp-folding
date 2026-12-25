module

public import HP3D.Rows

/-! The data used by the B and C fees at one of the eight incident
tetrahedra. Three triples give the indices of each neighbor and
the two sites across its edge. -/
@[expose] public section
namespace HP3D.Mask
open FccHP Upper Check

abbrev Edge := ℕ × ℕ × ℕ
abbrev Face := Edge × Edge × Edge

def edge (p q r : Site) : Edge := (ix p,ix (p-q),ix (p-r))
def face (t : Trio) : Face :=
  (edge t.p t.q t.r,edge t.q t.p t.r,edge t.r t.p t.q)

def takeBit (n i : ℕ) := n >>> i % 2
def inside (n : ℕ) (e : Edge) := takeBit n e.1
def outside (n : ℕ) (e : Edge) := takeBit n e.2.1 + takeBit n e.2.2
def color (h o : ℕ) (e : Edge) := if h = 0 then inside o e else 1-inside o e
def acrossN (h o : ℕ) (e : Edge) := if h = 0 then outside o e else 2-outside o e
def mixedN (o m : ℕ) (e : Edge) := 2*outside o e + inside m e

def pairN (h bad o m : ℕ) (a b : Edge) :=
  bRaw h (mixedN o m a) (mixedN o m b) (9*bad + 3*outside m a + outside m b)

def feeB (h bad o m : ℕ) (s : Face) :=
  let (p,q,r) := s
  if h + color h o p + color h o q + color h o r = 2 then
    if h = color h o p then pairN h bad o m q r
    else if h = color h o q then pairN h bad o m p r
    else pairN h bad o m p q
  else 2048

def feeC (h o m : ℕ) (s : Face) :=
  let (p,q,r) := s
  cRaw h (color h o p + 2*inside m p) (color h o q + 2*inside m q) (color h o r + 2*inside m r)
    (acrossN h o p) (acrossN h o q) (acrossN h o r)

def price (h bad o m : ℕ) (s : Face) := feeB h bad o m s + feeC h o m s

def valid (p q r : Site) := p ∈ dirs ∧ p-q ∈ dirs ∧ p-r ∈ dirs

instance (p q r : Site) : Decidable (valid p q r) := by unfold valid; infer_instance

theorem faces_valid : ∀ t ∈ octants, valid t.p t.q t.r ∧ valid t.q t.p t.r ∧ valid t.r t.p t.q :=
  by decide +kernel

variable {w : Word} (f : Fold w) (x : Site)

abbrev O := code (opp f x)
abbrev M := code (marked f x)

theorem color_eq {p q r : Site} (h : valid p q r) :
    color (tone f x) (O f x) (edge p q r) = tone f (x+p) := (tone_eq f x h.1).symm

theorem inside_eq {p q r : Site} (h : valid p q r) :
    inside (M f x) (edge p q r) = mark f x (x+p) := mark_eq f x h.1

theorem outside_eq {p q r : Site} (h : valid p q r) :
    outside (M f x) (edge p q r) = outerMarks f x (x+p) (x+q) (x+r) := by
  change bit _ (p-q) + bit _ (p-r) = _
  rw [mark_eq f x h.2.1,mark_eq f x h.2.2,outerMarks,
    show x+(x+p)-(x+q) = x+(p-q) by abel,show x+(x+p)-(x+r) = x+(p-r) by abel]

theorem bit_le (n : ℕ) (p : Site) : bit n p < 2 := Nat.mod_lt _ (by decide)

theorem acrossN_eq {p q r : Site} (h : valid p q r) :
    acrossN (tone f x) (O f x) (edge p q r) = across f x (x+p) (x+q) (x+r) := by
  rw [across,show x+(x+p)-(x+q) = x+(p-q) by abel,show x+(x+p)-(x+r) = x+(p-r) by abel,
    tone_eq f x h.2.1,tone_eq f x h.2.2,acrossN]
  change (if tone f x = 0 then bit (O f x) (p-q) + bit (O f x) (p-r)
     else 2-(bit (O f x) (p-q) + bit (O f x) (p-r))) = _
  have := bit_le (O f x) (p-q)
  have := bit_le (O f x) (p-r)
  unfold O at *
  split <;> omega

theorem mixedN_eq {p q r : Site} (h : valid p q r) :
    mixedN (O f x) (M f x) (edge p q r) = mixedCode f x (x+p) (x+q) (x+r) := by
  rw [mixedN,inside_eq f x h,mixedCode,← acrossN_eq f x h,acrossN]
  have l : outside (O f x) (edge p q r) ≤ 2 := by
    change bit (O f x) (p-q) + bit (O f x) (p-r) ≤ 2
    have := bit_le (O f x) (p-q)
    have := bit_le (O f x) (p-r)
    omega
  split <;> omega

theorem c_eq {t : Trio} (ht : t ∈ octants) :
    (feeC (tone f x) (O f x) (M f x) (face t) : ℤ) - 256 =
    cornerC f x (x+t.p) (x+t.q) (x+t.r) := by
  obtain ⟨p,q,r⟩ := faces_valid t ht
  simp only [feeC,face,color_eq f x p,color_eq f x q,color_eq f x r,
    inside_eq f x p,inside_eq f x q,inside_eq f x r,acrossN_eq f x p,acrossN_eq f x q,acrossN_eq f x r]
  rfl

theorem b_eq {t : Trio} (ht : t ∈ octants) :
    (feeB (tone f x) (costly f x) (O f x) (M f x) (face t) : ℤ) - 2048 =
    cornerB f x (x+t.p) (x+t.q) (x+t.r) := by
  obtain ⟨p,q,r⟩ := faces_valid t ht
  simp only [feeB,face,color_eq f x p,color_eq f x q,color_eq f x r,pairN,
    mixedN_eq f x p,mixedN_eq f x q,mixedN_eq f x r,outside_eq f x p,
    outside_eq f x q,outside_eq f x r,cornerB,paired,priceB,label]
  split
  · split
    · rfl
    · split
      · rw [mixed_sym f x (x+t.r) (x+t.q) (x+t.p),outer_sym f x (x+t.r) (x+t.q) (x+t.p)]
      · rw [mixed_sym f x (x+t.p) (x+t.r) (x+t.q),outer_sym f x (x+t.p) (x+t.r) (x+t.q),
          mixed_sym f x (x+t.q) (x+t.r) (x+t.p),outer_sym f x (x+t.q) (x+t.r) (x+t.p)]
  · decide

theorem price_eq {t : Trio} (ht : t ∈ octants) :
    cost f x t = (price (tone f x) (costly f x) (O f x) (M f x) (face t) : ℤ) - 2304 := by
  rw [cost,← c_eq f x ht,← b_eq f x ht,price]
  omega

theorem cost_perm (p q r : Site) :
    cost f x ⟨p,q,r⟩ = cost f x ⟨q,p,r⟩ ∧ cost f x ⟨p,q,r⟩ = cost f x ⟨p,r,q⟩ := by
  obtain ⟨a,b⟩ := symB f x (x+p) (x+q) (x+r)
  obtain ⟨c,d⟩ := symC f x (x+p) (x+q) (x+r)
  exact ⟨congrArg₂ (· + ·) a c,congrArg₂ (· + ·) b d⟩

theorem six (t : Trio) : ((orderings t).map (cost f x)).sum = 6*cost f x t := by
  rcases t with ⟨p,q,r⟩
  simp only [orderings,orders,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [← (cost_perm f x q p r).2,← (cost_perm f x p r q).1,← (cost_perm f x r p q).2,
    ← (cost_perm f x p r q).1,← (cost_perm f x p q r).1,← (cost_perm f x p q r).2]
  omega

theorem many (l : List Trio) : ((l.flatMap orderings).map (cost f x)).sum =
    6*(l.map (cost f x)).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,six,ih,
      List.map_cons,List.sum_cons,mul_add]

def bill (h bad o m : ℕ) := ((octants.map face).map (price h bad o m)).sum

theorem bill_eq : (∑ t ∈ bearings, cost f x t) =
    6*((bill (tone f x) (costly f x) (O f x) (M f x) : ℤ) - 18432) := by
  rw [bearings,List.sum_toFinset _ distinct,expand,many,bill,List.map_map]
  have h (l : List Trio) (hl : ∀ t ∈ l, t ∈ octants) :
      (l.map (cost f x)).sum =
      ((l.map (price (tone f x) (costly f x) (O f x) (M f x) ∘ face)).sum : ℤ) - 2304*l.length := by
    induction l with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Function.comp_apply,
        price_eq f x (hl t (List.mem_cons_self ..)),ih (fun a e => hl a (List.mem_cons_of_mem _ e))]
      omega
  rw [h octants (fun _ e => e)]
  rfl

end HP3D.Mask
