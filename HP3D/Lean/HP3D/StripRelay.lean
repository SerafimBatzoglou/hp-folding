module

public import HP3D.StripTrain

/-! An interface for a proof which can inspect the next row before committing to its own closing shape. Boundary credits are signed and may be restricted to selected catalogue entries. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library
namespace Train

abbrev Credit := ℕ → ℤ → Prop

def Fits (l : List Call) (i : ℕ) := ∀ c ∈ l.head?, c.i=i

def Links (l : List Call) (j : ℕ) :=
  ∀ c ∈ l.getLast?, ∀ d : Call, d.i=j → c.Next d

def Plan (M : ℕ) (a : Credit) (f : Flags) (z : ℤ) :=
  ∃ l i v, Good M l ∧ Fits l i ∧ a i v ∧ (∃ t, f=word l ++ t) ∧
    z ≤ 200*(total l : ℤ)+v

def Relay (M : ℕ) (a b : Credit) (u : Flags) (z : ℤ) :=
  ∀ (f : Flags) (v : ℤ), Plan M b f v → Plan M a (u++f) (z+v)

variable {M : ℕ} {a b g : Credit} {u w f : Flags} {l t : List Call} {i j : ℕ} {z v : ℤ}

theorem Fits.append (e : Fits l i) (h : l ≠ []) : Fits (l++t) i := by
  cases l with
  | nil => contradiction
  | cons => simpa [Fits] using e

theorem Good.append (h : Good M l) (k : Good M t) (p : Links l j) (e : Fits t j) :
    Good M (l++t) := by
  refine ⟨?_,List.isChain_append.mpr ⟨h.2,k.2,?_⟩⟩
  · intro c d
    exact (List.mem_append.mp d).elim (h.1 c) (k.1 c)
  exact fun c r d s => p c r d (e d s)

theorem word_append : word (l++t) = word l ++ word t := by simp [word]
theorem total_append : total (l++t) = total l + total t := by simp [total]

theorem Relay.of_payments
    (p : ∀ j r, b j r →
      ∃ l i s, Good M l ∧ l ≠ [] ∧ Fits l i ∧ a i s ∧ word l=u ∧ Links l j ∧
        z+r ≤ 200*(total l:ℤ)+s) : Relay M a b u z := by
  intro f v h
  obtain ⟨t,j,r,k,e,d,⟨q,rfl⟩,m⟩ := h
  obtain ⟨l,i,s,g,y,o,c,rfl,x,n⟩ := p j r d
  refine ⟨l++t,i,s,g.append k x e,o.append y,c,⟨q,?_⟩,?_⟩
  · simp only [word_append,List.append_assoc]
  rw [total_append,Nat.cast_add]
  omega

theorem Relay.single
    (p : ∀ j r, b j r →
      ∃ (c : Call) (s : ℤ), c.amount ≤ M ∧ a c.i s ∧ c.word=u ∧
        (∀ d : Call, d.i=j → c.Next d) ∧ z+r ≤ 200*(c.amount:ℤ)+s) :
    Relay M a b u z := by
  apply Relay.of_payments
  intro j r h
  obtain ⟨c,s,e,t,v,x,m⟩ := p j r h
  exact ⟨[c],c.i,s,⟨by simpa using e,by simp⟩,by simp,by simp [Fits],t,
    by simpa [word] using v,by simpa [Links] using x,by simpa [total] using m⟩

theorem Relay.weaken (h : Relay M a b u z) (k : v ≤ z) : Relay M a b u v := by
  intro f r q
  obtain ⟨l,i,s,e,x,d,t,y⟩ := h f r q
  exact ⟨l,i,s,e,x,d,t,by omega⟩

theorem Relay.skip (h : ∀ i r, b i r → ∃ s, a i s ∧ z+r ≤ s) :
    Relay M a b [] z := by
  intro f v k
  obtain ⟨l,i,r,e,x,d,t,y⟩ := k
  obtain ⟨s,p,q⟩ := h i r d
  exact ⟨l,i,s,e,x,p,t,by omega⟩

theorem Relay.join (h : Relay M a b u z) (k : Relay M b g w v) :
    Relay M a g (u++w) (z+v) := by
  intro f r t
  rw [List.append_assoc,add_assoc]
  exact h _ _ (k _ _ t)

theorem Plan.stop (h : a i v) (k : z ≤ v) : Plan M a f z :=
  ⟨[],i,v,⟨by simp,by simp⟩,by simp [Fits],h,⟨f,rfl⟩,by simpa [total]⟩

theorem Plan.offer (h : Plan M a f z) {B : ℕ} (k : ∀ i r, a i r → r ≤ B) :
    ∃ v, Offered (12018+4*M) f v ∧ z ≤ 100*(v:ℤ)+(400*M+B:ℕ) := by
  obtain ⟨l,i,s,g,_,d,⟨r,rfl⟩,e⟩ := h
  obtain ⟨v,⟨m,w,t,x,y,p⟩,q⟩ := g.offer
  refine ⟨v,⟨m,w,t,x,y++r,by rw [p,List.append_assoc]⟩,?_⟩
  have := k i s d
  omega

end Train
end Detour.Library

end HP3D.Profile.Runs.Strip
