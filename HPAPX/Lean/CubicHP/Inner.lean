module

public import CubicHP.EarlyPosition

/-! Every lateral inner pair belongs to an actual four-dimer event.
    Its white lane is the intermediate lane of that switch. -/
@[expose] public section
namespace CubicHP

theorem level_inner {n : Site} (h : n ∈ dirs) (x : Site) :
    level (Fold.inner x n) % 2 ≠ level x % 2 := by
  have unit : ∀ v ∈ dirs, level v = 1 ∨ level v = -1 := by decide
  have a := unit n h
  simp only [Fold.inner,hop,level,Prod.fst_add,Prod.snd_add] at a ⊢
  omega

namespace Spell
open Fold
variable {g m B : ℕ} {ss : List Strand} {f : Fold (word g m ss)} {x v t y : Site}

/-- An inner bond at a central gap, with both endpoints exposed toward
    that gap and a double layer across it. -/
def Inside (f : Fold (word g m ss)) (x v : Site) :=
  f.Face x v ∧ f.Two (hop x v) (-v)

theorem Inside.shift (p : Inside f x v) (a : Across v t) (c : f.Clean 7 x) :
    Inside f (x+t) v := by
  refine ⟨p.1.shift (syntax_word ..) c.weaken a,?_⟩
  rw [hop_slide]
  have cl : f.Clean 3 (hop x v) := fun _ h =>
    c _ (box_add (r := 4) (s := 3) (hop_step p.1.unit) h)
  exact p.2.shift (syntax_word ..) cl a.neg

/-- An occurrence of the first lateral bond in an oriented switch.
    The first site lies in the black entering lane. Its own letter
    parity is the opposite of the lane's triple-terminal parity. -/
def TurnAt (f : Fold (word g m ss)) (x y v : Site) :=
  ∃ e : Event g m ss, ∃ i j t u, Directed e i j ∧ e.q = 4 ∧
    i.val % 2 = black ss ∧ f.Width (f.pos i) (-v) 2 ∧
    Across (-v) t ∧ Across (-v) u ∧ t+u ≠ 0 ∧
    f.Switch (f.pos i) (-v) t u ∧ f.pos j = acrossGate (f.pos i) (-v) 2+t+u ∧
    x = inner (f.pos i) (-v) ∧ y = x+t

theorem recover_turn (h : Roles B ss) (p : f.Paired x y) (ins : Inside f x v)
    (c : f.Ready (50*B+110) x) {e : Event g m ss} {i j k}
    (d : Directed e i j) (a : Early i j e.q k) (eq : f.pos k = x) :
    TurnAt f x y v := by
  subst x
  have s := syntax_word g m ss
  obtain ⟨l,r⟩ := a.near
  have cl : f.Ready (50*B+101) (f.pos i) := c.index (by omega) (by omega)
  obtain ⟨n,face⟩ := Tip_three s d.program.1 cl.clean.weaken
  have law := forced s d.program.2 face cl.weaken (widths h face cl)
  obtain ⟨rfl,q4,pos⟩ := inner_position s d.program.2 face cl.weaken law a ins.1 ins.2
  obtain ⟨w2,_,t,u,ht,hu,ne,b,ej⟩ := law.2.2.2 q4
  have k' := b.turn₁
  rw [← pos] at k'
  simp only [neg_neg,TurnAt]
  exact ⟨e,i,j,t,u,d,q4,d.black h q4,w2,ht,hu,ne,b,ej,pos,p.unique k'⟩

theorem inner_switch (h : Roles B ss) (p : f.Paired x (x+t)) (a : Across v t)
    (ins : Inside f x v) (c : f.Ready (50*B+111) x) :
    TurnAt f x (x+t) v ∨ TurnAt f (x+t) x v := by
  obtain ⟨_,_,_,_,d,b,hit⟩ := early h p
  rcases hit with eq|eq
  · exact .inl (recover_turn h p ins c.weaken d b eq)
  · exact .inr (recover_turn h p.flip (ins.shift a c.clean.weaken) (c.move a.unit) d b eq)

theorem TurnAt.entry_color (q : TurnAt f x y v) {k} (hit : f.pos k = x) :
    k.val % 2 ≠ black ss := by
  obtain ⟨_,i,_,_,_,_,_,col,w2,_,_,_,_,_,e,_⟩ := q
  rw [← col,ne_eq,← f.parity,hit,e]
  exact level_inner w2.start.1.unit _

theorem TurnAt.partner (q : TurnAt f x y v) :
    ∃ u, Across v u ∧ f.Paired (hop y v) (hop y v+u) := by
  obtain ⟨_,i,_,t,u,_,_,_,_,_,hu,_,b,_,rfl,rfl⟩ := q
  have a := hu.neg
  rw [neg_neg] at a
  have step : hop (inner (f.pos i) (-v) + t) v = hop (f.pos i) (-v) + -v + t := by
    rw [hop_slide,inner]
    have eq := hop_back (hop (f.pos i) (-v) + -v) (-v)
    rw [neg_neg] at eq
    rw [eq]
  exact ⟨u,a,by rw [step]; exact b.turn₂⟩

/-- In the white lane the inner lateral bond forces a lateral bond on
    the opposite inner face, with no prescribed transverse partner. -/
theorem inner_propagate (h : Roles B ss) (p : f.Paired x (x+t)) (a : Across v t)
    (ins : Inside f x v) (c : f.Ready (50*B+111) x)
    {k} (hit : f.pos k = x) (col : k.val % 2 = black ss) :
    ∃ u, Across v u ∧ f.Paired (hop x v) (hop x v+u) := by
  rcases inner_switch h p a ins c with q|q
  · exact (q.entry_color hit col).elim
  · exact q.partner

end Spell
end CubicHP
