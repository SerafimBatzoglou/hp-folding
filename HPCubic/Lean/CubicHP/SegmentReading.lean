module

public import CubicHP.SegmentGraph

/-! A reverse dictionary applied to a flipped stream gives a forward
tiling in the true reading order. Disjoint segments can then be
reordered and embedded with arbitrary ordinary intervals in the gaps. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier

variable {w v u m a : Stream} {l h i j : Bool} {g : Menu} {k n : ℕ}

theorem Reads.append (p : Reads m w v) (u : Stream) : Reads m (w++u) (v++u) := by
  induction m generalizing w with
  | nil => rw [Reads] at p; rw [p,Reads]
  | cons _ _ ih =>
    cases w with
    | nil => exact False.elim p
    | cons => exact ⟨p.1,ih p.2⟩

theorem Reads.trans (p : Reads m w v) (q : Reads a v u) : Reads (m++a) w u := by
  induction m generalizing w with
  | nil => rw [Reads] at p; exact p.symm ▸ q
  | cons _ _ ih =>
    cases w with
    | nil => exact False.elim p
    | cons => exact ⟨p.1,ih p.2⟩

theorem Reads.rev (p : Reads m w v) :
    ∃ z, w = z++v ∧ Reads m.reverse z.reverse [] := by
  induction m generalizing w with
  | nil => exact ⟨[],p,rfl⟩
  | cons a m ih =>
    cases w with
    | nil => exact False.elim p
    | cons x w =>
      obtain ⟨z,e,t⟩ := ih p.2
      refine ⟨x::z,by rw [e,List.cons_append],?_⟩
      rw [List.reverse_cons,List.reverse_cons]
      exact (t.append [x]).trans (show Reads [a] [x] [] from ⟨p.1,rfl⟩)

def reverseRule (r : Rule) : Rule := (r.1.reverse,r.2)

theorem Earn.append (p : Earn g w n) (q : Earn g v k) : Earn g (w++v) (n+k) := by
  induction p with
  | nil => simpa using q
  | skip x _ ih => exact .skip x ih
  | take t r _ ih =>
    rw [Nat.add_assoc]
    exact .take t (r.append v) ih

theorem Earn.rev (p : Earn g w n) : Earn (g.map reverseRule) w.reverse n := by
  induction p with
  | nil => exact .nil
  | skip x _ ih =>
    rw [List.reverse_cons]
    exact ih.append (.skip x .nil)
  | @take w v n r t p _ ih =>
    obtain ⟨z,e,a⟩ := p.rev
    rw [e,List.reverse_append,Nat.add_comm]
    have h : Earn (g.map reverseRule) z.reverse (r.2+0) :=
      .take (r := reverseRule r) (List.mem_map_of_mem (f := reverseRule) t) a .nil
    exact ih.append h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem reverse_menu (l h : Bool) : (menu l h true).map reverseRule = menu l h false := by
  cases l <;> cases h <;> decide +kernel

def Segment.line (s : Segment) (i j : Bool) : Stream :=
  let w := streams s.hist s.runs
  let back := if s.rev then !j else j
  if i = s.rev then (if back then w.b.reverse else w.a)
  else (if back then w.d.reverse else w.c)

theorem Earn.forward {d : Bool} (p : Earn (menu l h d) w n) :
    Earn (menu l h false) (if d then w.reverse else w) n := by
  cases d
  · exact p
  have a := p.rev
  rw [reverse_menu] at a
  exact a

theorem Segment.Claim.line {s : Segment} (p : s.Claim l h i j n) :
    Earn (menu l h false) (s.line i j) n := by
  unfold Segment.Claim at p
  have a := Earn.forward p
  simp only [Segment.line]
  split_ifs at a ⊢ <;> exact a

theorem Combined.permute {ss ts : List Segment} (e : ss.Perm ts)
    (p : Combined l h i j ss n) : Combined l h i j ts n := by
  induction e generalizing n with
  | nil => exact p
  | cons _ _ ih =>
    cases p with
    | cons x y => exact .cons x (ih y)
  | swap =>
    cases p with
    | cons x y =>
      cases y with
      | cons u v =>
        rw [Nat.add_left_comm]
        exact .cons u (.cons x v)
  | trans _ _ a b => exact b (a p)

theorem Earn.empty (w : Stream) : Earn g w 0 := by
  induction w with
  | nil => exact .nil
  | cons x _ ih => exact .skip x ih

/-- Segments occupy disjoint blocks in this reading. A gap before
any block and after the last may contain any number of letters. -/
inductive Fit (i j : Bool) : List Segment → Stream → Prop
  | nil (tail : Stream) : Fit i j [] tail
  | cons {ss w} (gap : Stream) (s : Segment) : Fit i j ss w →
      Fit i j (s::ss) (gap ++ (s.line i j ++ w))

theorem Fit.earn {ss : List Segment} (f : Fit i j ss w) (p : Combined l h i j ss n) :
    Earn (menu l h false) w n := by
  induction f generalizing n with
  | nil =>
    cases p
    exact .empty _
  | cons gap s _ ih =>
    cases p with
    | cons x y =>
      have z := x.line.append (ih y)
      simpa only [Nat.zero_add] using (Earn.empty gap).append z

def Placed (i j : Bool) (ss : List Segment) (w : Stream) :=
  ∃ ts, ss.Perm ts ∧ Fit i j ts w

theorem Placed.earn {ss : List Segment} (f : Placed i j ss w)
    (p : Combined l h i j ss n) : Earn (menu l h false) w n := by
  obtain ⟨_,e,t⟩ := f
  exact t.earn (p.permute e)

abbrev Lines := Bool → Bool → Stream

structure Division (P : ℕ) (f : Lines) : Prop where
  parts : ∃ ss : List Segment, ss.length ≤ 3 ∧ P ≤ total ss + 18 ∧
    ∀ i j, Placed i j ss (f i j)

/-- Each chosen price dominates every ordinary forward grammar
tiling of its own linear reading. -/
def Expands (f : Lines) (r : Bands.Rows) :=
  ∀ l h i j n, Earn (menu l h false) (f i j) n → n ≤ (r i (l,h,j)).price

theorem Division.support {P : ℕ} {f : Lines} {r : Bands.Rows} (d : Division P f)
    (e : Expands f r) : ∃ ss, Supports P r ss := by
  obtain ⟨ss,a,b,t⟩ := d.parts
  exact ⟨ss,a,b,fun l h i j n p => e l h i j n ((t i j).earn p)⟩

end CubicHP.Ratio.Frontier
