module

public import SquareFold.CutUnsigned

/-! Strengthening of DrawingBonus, DrawingRing, DrawingMiddle, DrawingTall, DrawingZig, DrawingSigned, DrawingOptions, DrawingPending with monotone arms. -/
@[expose] public section
open SquareFold.Sweep

namespace SquareFold.Drawing
open SquareHP Rung

variable {a b c : ℤ}
variable {f g : ℕ} {d e R : ℤ} {M : ℤ → Prop} {x y z : ℤ × ℤ}

theorem bonuses_up (t : Tile f g d e) (up : Climb t) (hf : flat f) (hg : flat g)
    (room : d+e < R) (hd : 0 < d) (A : M d) (B : M (R-e))
    (u : Bit a (t.Earn R M x)) (v : Bit b (t.Earn R M y)) (w : Bit c (t.Earn R M z))
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (tx : (d,R-e) ≠ x) (ty : (d,R-e) ≠ y) (tz : (d,R-e) ≠ z) :
    Supplies f g d e R M (2*(1+a+b+c)) := by
  obtain ⟨X,cx,px⟩ := u.pack
  obtain ⟨Y,cy,py⟩ := v.pack
  obtain ⟨Z,cz,pz⟩ := w.pack
  have dis : Disjoint X Y := Finset.disjoint_left.mpr fun i j k =>
    xy ((px i j).1.symm.trans (py i k).1)
  have dis' : Disjoint (X ∪ Y) Z := by
    rw [Finset.disjoint_left]
    intro i j k
    rcases Finset.mem_union.mp j with q|q
    · exact xz ((px i q).1.symm.trans (pz i k).1)
    exact yz ((py i q).1.symm.trans (pz i k).1)
  refine ⟨(X ∪ Y ∪ Z).card,?_,Uphill.one t up (Or.inl hf) (Or.inl hg) room ?_⟩
  · rw [Finset.card_union_of_disjoint dis',Finset.card_union_of_disjoint dis]
    omega
  apply t.with_rung (Or.inl hd) A B
  · intro i hi
    simp only [Finset.mem_union] at hi
    rcases hi with (j|j)|j
    · exact (px i j).2
    · exact (py i j).2
    exact (pz i j).2
  intro h
  simp only [Finset.mem_union] at h
  rcases h with (j|j)|j
  · exact tx (px _ j).1
  · exact ty (py _ j).1
  exact tz (pz _ j).1

end SquareFold.Drawing

namespace SquareFold.Drawing
open SquareHP Rung

variable {d : ℤ} {A : ℤ → Prop} {F : Prop} {s : Replay.Ends}

theorem ring_of_mem_up {b : Bool} {p : Choice} (a : Marked s d A)
    (free : b = true → F) (allowed : p ∈ Replay.loops s b) : ∃ r : Ring d A F p, Rising r.arm.path d := by
  rw [Replay.loops] at allowed
  split at allowed
  · obtain rfl := List.mem_singleton.mp allowed
    exact ⟨direct a (a.short.mp ‹_›) F,rising_rise (by decide : (0:ℤ) ≤ 0)⟩
  have q : 4 ≤ d := by
    have : d ≠ 2 := mt a.short.mpr ‹_›
    have := a.len
    have := a.ev
    omega
  rcases List.mem_append.mp allowed with h|h
  · obtain rfl := List.mem_singleton.mp h
    refine ⟨upperLoop a q F,?_⟩
    apply rising_rise; omega
  split at h
  · obtain rfl := List.mem_singleton.mp h
    refine ⟨lowerLoop a q (free ‹_›),?_⟩
    apply rising_rise; omega
  simp at h

end SquareFold.Drawing

namespace SquareFold.Drawing
open SquareHP Rung

variable {d e R : ℤ} {M : ℤ → Prop} {s t : Replay.Ends} {f : ℕ} {p q : Choice}

theorem ring_pair_up (hf : flat f) (room : d+e < R) (x : M d) (y : M (R-e))
    (a : Ring d M (west f) p) (b : Ring e (fun i => M (R-i)) (east f) q) (ra : Rising a.arm.path d)
    (rb : Rising b.arm.path e) :
    Supplies f (p.1+2*q.1) d e R M (2*(1+p.2.1+q.2.1+p.2.2*q.2.2)) := by
  have := a.ray
  have := b.ray
  have hg : flat (p.1+2*q.1) := by unfold flat; omega
  let z := horizontal hf hg (pair a.arm b.arm) id id
    (by unfold west; omega) (by unfold east; omega)
  have u : Bit p.2.1 (z.Earn R M (a.i,a.j)) := a.bonus.map (z.onA room)
  have v : Bit q.2.1 (z.Earn R M (R-b.j,R-b.i)) := by
    apply b.bonus.map
    intro h
    exact z.onB room ⟨h.low,h.high,h.sep,h.a,h.b,reflect_step h.near⟩
  have w : Bit (p.2.2*q.2.2) (z.Earn R M (a.u,R-b.u)) := by
    refine a.mid.both b.mid (fun i j =>
      z.across room a.lo.le a.hi.le b.lo.le b.hi.le (Or.inl a.lo) (Or.inl a.hi) i j ?_)
    change Adj (a.arm.path a.u) (reflect (b.arm.path b.u))
    rw [a.atMid,b.atMid]
    decide
  have := a.h
  have := b.h
  have := a.ord
  have := a.hi
  have := b.hi
  apply bonuses_up z (climb_flat (Ascends.pair_of ra rb)) hf hg room a.arm.span x y u v w
  all_goals simp only [ne_eq,Prod.mk.injEq]; omega

theorem marked_middle_up (a : Marked s d M) (b : Marked t e (fun i => M (R-i)))
    (room : d+e < R) (hf : flat f)
    (lp : p ∈ Replay.loops s (f%2 == 1))
    (rp : q ∈ Replay.loops t (decide (f ≥ 2))) :
    Supplies f (p.1+2*q.1) d e R M (2*(1+p.2.1+q.2.1+p.2.2*q.2.2)) := by
  obtain ⟨u,ru⟩ := ring_of_mem_up (F := west f) a (fun h => beq_iff_eq.mp h) lp
  obtain ⟨v,rv⟩ := ring_of_mem_up (F := east f) b (fun h => of_decide_eq_true h) rp
  exact ring_pair_up hf room a.finish b.finish u v ru rv

end SquareFold.Drawing

namespace SquareFold.Drawing
open SquareHP Rung

variable {f : ℕ} {d e R : ℤ} {s t : Replay.Ends} {M : ℤ → Prop}

theorem marked_tall_up (a : Marked s d M) (b : Marked t e (fun i => M (R-i)))
    (room : d+e < R) (hf : flat f) (u : s.short = false) (v : t.short = false) :
    Supplies f 3 d e R M (2*(1+s.front*t.front+s.back*t.back)) := by
  have ed := a.ev
  have ee := b.ev
  have hd : 4 ≤ d := by have := a.len; have : d ≠ 2 := (fun q => by simpa [u] using a.short.mpr q); omega
  have he : 4 ≤ e := by have := b.len; have : e ≠ 2 := (fun q => by simpa [v] using b.short.mpr q); omega
  let A := tall d 4 (by decide) hd ed
  let B := tall e 4 (by decide) he ee
  have bf : flat 3 := by unfold flat; decide
  let z := horizontal hf bf (pair A B) False.elim False.elim
    (fun _ => trivial) (fun _ => trivial)
  have x : Bit (s.front*t.front) (z.Earn R M (1,R-1)) := by
    refine a.front.both b.front (fun p q => z.across room (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) p.2 q.2 ?_)
    change Adj (A.path 1) (reflect (B.path 1))
    rw [(tall_marks hd ed).1,(tall_marks he ee).1]
    decide
  have y : Bit (s.back*t.back) (z.Earn R M (d-1,R-(e-1))) := by
    refine a.back.both b.back (fun p q => z.across room (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) p.2 q.2 ?_)
    change Adj (A.path (d-1)) (reflect (B.path (e-1)))
    rw [(tall_marks hd ed).2,(tall_marks he ee).2]
    decide
  have empty : Bit 0 (z.Earn R M (0,0)) := Or.inl rfl
  have result := bonuses_up z (climb_flat (Ascends.pair_of rising_tall rising_tall)) hf bf room (by omega) a.finish b.finish x y empty
    (by simp; omega) (by simp) (by simp; omega)
    (by simp; omega) (by simp; omega) (by simp; omega)
  rwa [add_zero] at result

end SquareFold.Drawing

namespace SquareFold.Drawing
open SquareHP Rung

variable {f : ℕ} {d e R : ℤ} {s t : Replay.Ends} {M : ℤ → Prop}

theorem marked_right_up (a : Marked s d M) (b : Marked t e (fun i => M (R-i)))
    (room : d+e < R) (hf : flat f) (u : east f) (v : s.short ∨ west f) :
    Supplies f (if t.short then 2 else 0) d e R M (2*(2+s.back+t.front)) := by
  have hd := a.len
  have he := b.len
  have ed := a.ev
  have ee := b.ev
  have bf : flat (if t.short then 2 else 0) := by unfold flat; split <;> decide
  let l := slideRight d e hd he ed ee
  let z := horizontal hf bf l (by
    intro p
    rcases v with q|q
    · have := a.short.mp q
      omega
    exact q) (fun _ => u) (by unfold west; split <;> omega)
    (by split <;> intro q; exact b.short.mp ‹_›; unfold east at q; omega)
  have cross : Bit 1 (z.Earn R M (d,R-0)) := by
    refine Or.inr ⟨rfl,z.across room (by omega) le_rfl le_rfl (by omega)
      (by omega) (by omega) a.finish b.start ?_⟩
    exact bonus_right l
  have x : Bit s.back (z.Earn R M (0,d-1)) := by
    apply a.back.map
    rintro ⟨h,m⟩
    apply z.onA room
    refine ⟨le_rfl,by omega,by omega,a.start,m,?_⟩
    change Adj (bend (d/2-1) 0) (bend (d/2-1) (d-1))
    rw [bend,ite_eq_left (by omega),bend,ite_eq_right (by omega),Fan.adj_iff]
    omega
  have y : Bit t.front (z.Earn R M (R-e,R-1)) := by
    apply b.front.map
    rintro ⟨h,m⟩
    apply z.onB room
    refine ⟨by decide,le_rfl,by omega,m,b.finish,?_⟩
    apply reflect_step
    change Adj (bend (e/2) 1) (bend (e/2) e)
    rw [bend,ite_eq_left (by omega),bend,ite_eq_right (by omega),Fan.adj_iff]
    omega
  exact bonuses_up z (climb_flat ascends_slide) hf bf room (by omega) a.finish b.finish cross x y
    (by simp; omega) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega) (by simp; omega)

theorem marked_left_up (a : Marked s d M) (b : Marked t e (fun i => M (R-i)))
    (room : d+e < R) (hf : flat f) (u : west f) (v : t.short ∨ east f) :
    Supplies f (if s.short then 1 else 0) d e R M (2*(2+t.back+s.front)) := by
  have eq : (fun i => M (R-(R-i))) = M := by
    funext i
    rw [show R-(R-i)=i by omega]
  have c : Marked s d (fun i => M (R-(R-i))) := by rwa [eq]
  have h : f=1 ∨ f=3 := by unfold flat at hf; unfold west at u; omega
  have p := marked_right_up (f := Replay.flip f) b c (by omega)
    (by rcases h with rfl|rfl <;> unfold flat <;> decide)
    (by rcases h with rfl|rfl <;> decide)
    (v.imp_right (by rcases h with rfl|rfl <;> decide))
  have q := p.flip
  rwa [flip_twice,eq,show Replay.flip (if s.short then 2 else 0) =
    (if s.short then 1 else 0) by split <;> rfl] at q

end SquareFold.Drawing

namespace SquareFold.Drawing

theorem signed_up {x y : Replay.Gaps} {d e R v : ℤ} {f g : ℕ} {M : ℤ → Prop}
    (a : Marked (Replay.ends x) d M) (b : Marked (Replay.ends y) e (fun i => M (R-i)))
    (room : d+e < R) (hf : flat f)
    (option : (g,v) ∈ Replay.horizontal x y f) : Supplies f g d e R M v := by
  simp only [Replay.horizontal,List.mem_append] at option
  rcases option with ((s|s)|s)|s
  · split at s
    · rename_i h
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
      exact marked_tall_up a b room hf h.1 h.2
    simp at s
  · split at s
    · rename_i h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
      exact marked_right_up a b room hf h.1 (h.2.imp_right (fun q => beq_iff_eq.mp q))
    simp at s
  · split at s
    · rename_i h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
      exact marked_left_up a b room hf (beq_iff_eq.mp h.1) h.2
    simp at s
  obtain ⟨p,lp,hs⟩ := List.mem_flatMap.mp s
  obtain ⟨q,rp,u⟩ := List.mem_map.mp hs
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj u.symm
  exact marked_middle_up a b room hf lp rp

end SquareFold.Drawing

namespace SquareFold.Drawing
open Replay (Gaps span)

variable {x y : Gaps} {d e R v : ℤ} {M : ℤ → Prop} {f g t : ℕ}

theorem options_up (a : Chain x d M) (b : Chain y e (fun i => M (R-i)))
    (l : 0 < x.length) (r : 0 < y.length) (hf : valid f) (room : d+e < R)
    (opt : (g,v) ∈ Replay.options x y f t) : Supplies f g d e R M v := by
  simp only [Replay.options] at opt
  split at opt
  · split at opt
    · rename_i h
      exact signed_up (a.marked l h.2.1) (b.marked r h.2.2) room h.1 opt
    simp at opt
  split at opt
  · split at opt
    · simp at opt
    rename_i h
    obtain ⟨p,q,eq,b₁,b₂⟩ := b.split t
    have hl := a.minimum
    have hu := b₁.minimum
    rw [List.length_take] at hu
    have req : Request (span x) (span (y.take t)) (span (y.drop t)) d p q R M :=
      ⟨a.sizes,b₁.sizes,b₂.sizes,by omega,by omega,by omega,by omega,by omega,
       a.first,by simpa using b.first,a.last,b₁.last,b₂.last⟩
    rw [eq]
    exact req.unsigned_up hf opt
  simp at opt

end SquareFold.Drawing

namespace SquareFold.Drawing
open Replay (Record Gaps)

variable {r z : Record} {R A B : ℤ} {M : ℤ → Prop}

theorem orient_up {x y : Gaps} {d e v : ℤ} {f g t : ℕ} {side : Bool}
    (a : Chain x d M) (b : Chain y e (fun i => M (R-i)))
    (l : 0 < x.length) (u : 0 < y.length) (hf : valid f) (room : d+e < R)
    (opt : (g,v) ∈ pick x y f t side) :
    Supplies f (if side then Replay.flip g else g) d e R M v := by
  cases side with
  | false => exact options_up a b l u hf room opt
  | true =>
    have eq : (fun i => M (R-(R-i))) = M := by
      funext i
      rw [show R-(R-i)=i by omega]
    have q : Chain x d (fun i => M (R-(R-i))) := by rwa [eq]
    have rev := options_up b q u l (flip_rules hf).1 (by omega)
      (show (g,v) ∈ Replay.options y x (Replay.flip f) t from opt)
    have hit := rev.flip
    rwa [flip_twice,eq] at hit

theorem Pending.move_up {w : ℕ} (p : Pending r R A B M) (use : Replay.move r w = some z) :
    ∃ d e, 2 ≤ d ∧ 2 ≤ e ∧ d+e < R ∧
      Supplies r.face z.face d e R M (z.value-r.value) ∧
      Pending z (R-d-e) (A-d) (B-e) (fun i => M (d+i)) := by
  obtain ⟨i,j,t,side,g,v,li,ui,lj,uj,opt,rfl⟩ := decoded use
  obtain ⟨d,a,da,x,xs⟩ := p.left.split i
  obtain ⟨e,b,eb,y,ys⟩ := p.right.split j
  have l : 0 < (r.a.take i).length := by rw [List.length_take]; omega
  have u : 0 < (r.b.take j).length := by rw [List.length_take]; omega
  have := x.sizes.lower
  have := y.sizes.lower
  have := x.minimum
  have := y.minimum
  have := xs.len
  have := ys.len
  have := p.room
  have q := orient_up x y l u p.face (by omega) opt
  refine ⟨d,e,by omega,by omega,by omega,?_,?_,?_,?_,by omega⟩
  · simpa only [add_sub_cancel_left] using q
  · obtain ⟨_,_,h⟩ := q
    exact h.ends.2
  · rw [show A-d=a by omega]
    exact xs
  rw [show B-e=b by omega,show (fun i => M (d+(R-d-e-i))) =
    (fun i => M (R-(e+i))) by funext i; rw [show d+(R-d-e-i)=R-(e+i) by omega]]
  exact ys

end SquareFold.Drawing
