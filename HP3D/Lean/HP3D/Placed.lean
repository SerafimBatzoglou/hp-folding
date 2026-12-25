module

public import HP3D.Links
public import HP3D.Turns

/-! A piece follows complete H-to-H gaps. Its last H is the first
H of the next piece. A site needs a witness only when counted. -/
@[expose] public section
namespace HP3D.Lower
open FccHP Letter Grid

def span (a : Gaps) := (body a).length

theorem core_split (a : Gaps) : core a = body a ++ [H] := by
  rw [← body_zero,body_add]; rfl

theorem core_length (a : Gaps) : (core a).length = span a + 1 := by simp [span,core_split]

theorem seam (a b : Gaps) : core (a ++ b) = body a ++ core b := by
  rw [core_split,core_split b,body_add,List.append_assoc]

theorem span_append (a b : Gaps) : span (a ++ b) = span a + span b := by
  simp [span,body_add]

theorem finalH (a : Gaps) : (core a)[span a]? = some H := by
  simp [core_split,span]

def Placed (a : Gaps) (s : Set Cell) (x y : Cell) (k : ℕ) (B : Finset Site) :=
  ∃ v, Trace s x y (span a) v ∧ Simple v (span a) ∧ Short k (steps v (span a)) ∧
    ∀ z ∈ B, ∃ i ≤ span a, (core a)[i]? = some H ∧ site (v i) = z

variable {a b : Gaps} {s t : Set Cell} {x y z : Cell} {k l : ℕ} {B C : Finset Site}

theorem endpoints (a : Gaps) (h : Wire s x y (span a) k) :
    Placed a s x y k {site x,site y} := by
  obtain ⟨v,p,q,r⟩ := h
  refine ⟨v,p,q,r,?_⟩
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl
  · exact ⟨0,Nat.zero_le _,by cases a <;> rfl,congrArg _ p.start⟩
  exact ⟨span a,le_rfl,finalH _,congrArg _ p.finish⟩

theorem Placed.mono (h : Placed a s x y k B) (sub : s ⊆ t) (le : k ≤ l) (keep : C ⊆ B) :
    Placed a t x y l C := by
  obtain ⟨v,p,q,r,c⟩ := h
  exact ⟨v,p.mono sub,q,r.mono le,fun d e => c d (keep e)⟩

theorem Placed.append (h : Placed a s x y k B) (g : Placed b t y z l C)
    (joint : ∀ d ∈ s, d ∈ t → d = y) :
    Placed (a ++ b) (s ∪ t) x z (k+l) (B ∪ C) := by
  obtain ⟨v,p,q,r,c⟩ := h
  obtain ⟨u,j,m,n,d⟩ := g
  have w := p.finish.trans j.start.symm
  unfold Placed
  rw [span_append]
  refine ⟨paste v (span a) u,p.append j,q.append p j m joint,?_,?_⟩
  · rw [steps_paste w]
    exact r.append n
  intro f hf
  rcases Finset.mem_union.mp hf with ha|hb
  · obtain ⟨i,hi,e,loc⟩ := c f ha
    refine ⟨i,by omega,?_,by rwa [paste_left v _ u hi]⟩
    rw [seam]
    rcases hi.eq_or_lt with rfl|l
    · unfold span
      rw [List.getElem?_append_right le_rfl,Nat.sub_self]
      cases b <;> rfl
    rw [core_split,List.getElem?_append_left l] at e
    exact (List.getElem?_append_left l).trans e
  obtain ⟨i,hi,e,loc⟩ := d f hb
  refine ⟨span a+i,by omega,?_,by rwa [paste_right w]⟩
  rw [seam,span,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,e]

theorem site_height (x : Cell) : height (site x) = 2*x 2 := by
  simp [height,site]
  omega

theorem path_bridge {n : ℕ} {v : Track} (h : Original v n)
    (bounds : ∀ i ≤ n, v 0 2 ≤ v i 2 ∧ v i 2 ≤ v n 2) : Bridge (path v n) := by
  refine ⟨h.route,?_⟩
  intro i hi
  rw [path_length] at hi
  have t : (path v n).sum = point (path v n) n := by simp [point,List.take_of_length_le]
  rw [t,location v n i (by omega),location v n n le_rfl]
  have := bounds i (by omega)
  have h0 : height (up-site (v 0)) = 2-2*v 0 2 := by simp [up,height,site]; omega
  rw [height_add,height_add,h0,site_height,site_height]
  omega

theorem Placed.bridge (h : Placed a s x y k B)
    (bounds : ∀ d ∈ s, x 2 ≤ d 2 ∧ d 2 ≤ y 2) :
    ∃ (p : Path) (ok : Fits (core a) (k+1) p),
      shift (up-site x) B ⊆ (ok.route.toRoute.walk ok.span).black := by
  obtain ⟨v,j,m,t,c⟩ := h
  have r : Original v (span a) := ⟨m,j.step⟩
  have br : Bridge (path v (span a)) := path_bridge r (by
    intro i hi
    rw [j.start,j.finish]
    exact bounds _ (j.inside i hi))
  have sh : Short (k+1) (path v (span a)) := by
    rw [Nat.add_comm k 1]
    exact (short_vertical 1).append t
  refine ⟨_,⟨by rw [path_length,core_length],br,sh⟩,?_⟩
  intro d hd
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨i,hi,hh,loc⟩ := c z hz
  have l : i < (core a).length := by rw [core_length]; omega
  rw [List.getElem?_eq_getElem l] at hh
  refine Finset.mem_image.mpr ⟨⟨i,l⟩,mem_hs.mpr (Option.some.inj hh),?_⟩
  change point (path v (span a)) i = _
  rw [location v _ _ hi,j.start,loc]

/-- Extending a bridge vertically over the final P run cannot
remove an earlier H. The final entry may have arbitrary size. -/
theorem Placed.fit (h : Placed a s x y k B) (m r : ℕ)
    (bounds : ∀ d ∈ s, x 2 ≤ d 2 ∧ d 2 ≤ y 2) (room : k+1+1 ≤ budget m (a ++ [r])) :
    ∃ (p : Path) (ok : Fits (body (a ++ [r])) (budget m (a ++ [r])) p),
      shift (up-site x) B ⊆ (ok.route.toRoute.walk ok.span).black := by
  obtain ⟨v,hv,hb⟩ := h.bridge bounds
  have ext : Fits (List.replicate r P) 1 (List.replicate r up) :=
    ⟨by simp,vertical r,short_vertical r⟩
  have ok := hv.append ext
  rw [body_last]
  refine ⟨_,⟨ok.span,ok.route,ok.short.mono room⟩,?_⟩
  intro d hd
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hb hd)
  let j := first (core a) (List.replicate r P)
  refine Finset.mem_image.mpr ⟨j.ix i,mem_hs.mpr ((j.letters i).trans (mem_hs.mp hi)),?_⟩
  change point (v ++ List.replicate r up) (j.ix i).val = point v i.val
  rw [j.index,show j.start = 0 from rfl,Nat.zero_add]
  exact point_left _ _ _ (by rw [hv.span]; exact i.isLt)

theorem Placed.earns (h : Placed a s x y k B) (m r : ℕ)
    (bounds : ∀ d ∈ s, x 2 ≤ d 2 ∧ d 2 ≤ y 2) (room : k+1+1 ≤ budget m (a ++ [r])) :
    credit (a ++ [r]) B ≤ 10*gain m (a ++ [r]) + 176280 := by
  obtain ⟨p,ok,q⟩ := h.fit m r bounds room
  have e := volume_mono q
  rw [volume_shift] at e
  have g := credit_le ok
  unfold credit at g ⊢
  omega

end HP3D.Lower
