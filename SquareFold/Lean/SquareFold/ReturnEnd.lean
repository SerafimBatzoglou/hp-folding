module

public import SquareFold.SiteRouting

/-! Recover the unused half contact when a reversed block closes
the drawing or leads directly to an overlapping final pair. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP SquareFold.Units Drawing
open Drawing.Opening (loss)
open Replay (Event translate dues assigned)

def Earned {w : Word} (b : Board w) (H : ℤ) :=
  ∃ f : Fold w, H ≤ 2*max 2 (SquareFold.paid f b.sites:ℤ)+1

variable {w : Word} {b : Board w} {s t X Y : Finset ℤ} {a c x y u v H K : ℤ}
  {p : ℕ}

theorem Earned.reduce (e : Earned b H) (le : K ≤ H) : Earned b K := by
  obtain ⟨f,r⟩ := e
  exact ⟨f,le.trans r⟩

theorem Earned.feed {fs : List Replay.Feed} {C : ℤ} {W : ℤ → Prop}
    (l : Layout b.sites K fs C W) (ok : Replay.Legal true fs p)
    (paid : H ≤ Replay.total fs+K-loss C) : Earned b H := by
  obtain ⟨r,z,lo⟩ := Replay.closed true ok
  obtain ⟨f,k⟩ := l.paid ok z
  change -1 ≤ r.value at lo
  exact ⟨f,by omega⟩

theorem Ended.extra (e : Ended b true X Y H) : Earned b (H+1) := by
  obtain ⟨_,_,_,_,_,_,p,mode,_,_,_,_,s,l,a,_⟩ := e
  have h := s.total_price
  have : Replay.reserve true p = 2 := by rcases mode with rfl|rfl <;> rfl
  exact Earned.feed l s.legal (by omega)

theorem History.finishExtra {z : Event} (h : History b true p u v c) (pv : p=1 ∨ p=2)
    (ok : Replay.admissible true p z)
    (a : Chain (side p (translate true p z) (translate true p z).a) (x-u) (b.after u))
    (r : Chain (side p (translate true p z) (translate true p z).b) (y-v)
      (fun i => b.right (v+i)))
    (room : 0 < gap x y)
    (bill : H ≤ c + 2 + (translate true p z).price - loss (gap x y)) :
    Earned b H := by
  obtain ⟨es,fs,D,J,s,l,cost,_⟩ := h
  have id : p = Drawing.mode fs := by cases s <;> rfl
  have feed : FeedStep (Drawing.mode fs) (translate true p z) (gap u v) (x-u) (y-v) (b.after u) := by
    rw [← id]
    refine ⟨by omega,a,?_,by unfold gap at *; omega⟩
    simpa only [side,b.opposite] using r
  have layout := l.next feed
  rw [show gap u v-(x-u)-(y-v)=gap x y by unfold gap; omega] at layout
  apply Earned.feed layout (s.step ok).legal
  have cap := s.total_price
  have : Replay.reserve true p = 2 := by rcases pv with rfl|rfl <;> rfl
  rw [show Replay.total (translate true p z :: fs) = _ + Replay.total fs from rfl]
  unfold loss at *
  split_ifs at * <;> omega

theorem Match.lastExtra (h : Match b s t a c x y) (prev : History b true p u v H)
    (pv : p=1 ∨ p=2) (l : b.hit u) (r : b.right v)
    (et : Entry s a x u p) (ft : Entry t c y v p) (bad : overlap s t a c) :
    Earned b (H+1+assigned true s t a c) := by
  let i := Tag.code s t a
  let j := Tag.code t s c
  obtain ⟨a₀,b₀⟩ := last_rule (by omega : p ≤ 2) i j
  have k := Replay.terminal_payment (m := p) bad
  have eq : loss (gap x y) = if a+c= -2 then 2 else 0 := by
    unfold loss
    simp only [h.unit]
  apply prev.finishExtra (z := .last i j) pv ⟨by omega,rfl,by omega⟩ _ _ h.pos
  · have val : (translate true p (.last i j)).price = 3 := by rcases pv with rfl|rfl <;> rfl
    rw [k,dues,val,eq]
    have := (Replay.tag_bound (Tag.code s t a) (Tag.code t s c)).2
    omega
  · rw [a₀]
    exact h.left.last_chain l et
  rw [b₀]
  exact h.right.last_chain r ft

end SquareFold.Sites
