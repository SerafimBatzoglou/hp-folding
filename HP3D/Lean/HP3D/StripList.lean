module

public import HP3D.StripDuo

/-! Payment of an arbitrary consecutive list follows from binary matching, local transitions and a uniform bound per pair. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library

def read (l : List Duo) := l.flatMap Duo.word
def income (l : List Duo) := (l.map Duo.amount).sum

def Valid (D : ℕ) (l : List Duo) :=
  12018 ≤ D ∧ (∀ p ∈ l, p.amount ≤ D) ∧ l.IsChain Duo.Next

def Offered (D : ℕ) (f : Flags) (v : ℕ) :=
  ∃ l, Valid D l ∧ v ≤ income l ∧ ∃ a b, f=a++read l++b

variable {l : List Duo} {w : Gaps} {D v : ℕ}

theorem Valid.lift (h : Valid D l) (e : flags w=read l) :
    ∃ t : List Move.Pair, Move.Valid D t ∧ Ticket.read (Move.book t)=w ∧
      Ticket.income (Move.book t)=income l ∧
      ∀ p x (g : flags x=Duo.word p), (p::l).IsChain Duo.Next →
        (p.build x g::t).IsChain Move.Follows := by
  induction l generalizing w with
  | nil =>
    have a : w=[] := by simpa [read,flags] using e
    subst w
    exact ⟨[],⟨by simp,by simp⟩,rfl,rfl,by simp⟩
  | cons p l ih =>
    rw [read,List.flatMap_cons] at e
    obtain ⟨x,y,rfl,a,b⟩ := flags_split e
    have q : Valid D l :=
      ⟨h.1,fun d k => h.2.1 d (List.mem_cons_of_mem _ k),h.2.2.tail⟩
    obtain ⟨t,m,r,i,s⟩ := ih q b
    refine ⟨p.build x a :: t,⟨?_,s _ _ a h.2.2⟩,?_,?_,?_⟩
    · rw [List.forall_mem_cons]
      exact ⟨Duo.legal a (h.2.1 p List.mem_cons_self) h.1,m.1⟩
    · change (Move.ticket (p.build x a)).word ++ Ticket.read (Move.book t)=_
      rw [Duo.full,r]
    · change (Move.ticket (p.build x a)).amount + Ticket.income (Move.book t)=
        p.amount+income l
      rw [Duo.earns,i]
    intro d f g u
    exact List.isChain_cons_cons.mpr
      ⟨(List.isChain_cons_cons.mp u).1.build g a,s _ _ a h.2.2⟩

theorem Offered.actual (h : Offered D (flags w) v) : Ticket.Offered D w v := by
  obtain ⟨l,t,g,x,y,e⟩ := h
  obtain ⟨u,b,rfl,a,_⟩ := flags_split e
  obtain ⟨p,q,rfl,_,f⟩ := flags_split a
  obtain ⟨m,h,k,j,_⟩ := t.lift f
  exact h.offer (by rwa [j]) ⟨p,b,by rw [k]⟩

theorem Offered.bound {N : ℕ} (h : Offered D (flags w) v) (e : D ≤ N) :
    v + 2*positives w ≤ 2*HP3D.value N w + 2*w.length + 2226 + 212*D :=
  h.actual.bound e

end Detour.Library

end HP3D.Profile.Runs.Strip
