module
public import TriAPX.Hull

/-! Record tight bounds on three axial coordinates. -/
@[expose] public section
namespace TriAPX
open Finset

def span (X : Finset Site) (v : Site → ℤ) (l h : ℤ) : Prop :=
  (∀ z ∈ X, l ≤ v z ∧ v z ≤ h) ∧
  (∃ z ∈ X, v z = l) ∧ ∃ z ∈ X, v z = h

theorem span_exists {X : Finset Site} (ne : X.Nonempty) (v : Site → ℤ) :
    ∃ l h, span X v l h := by
  obtain ⟨a,ha,la⟩ := exists_min_image X v ne
  obtain ⟨b,hb,hb'⟩ := exists_max_image X v ne
  exact ⟨v a,v b,fun z hz => ⟨la z hz,hb' z hz⟩,⟨a,ha,rfl⟩,b,hb,rfl⟩

structure Bounds (X : Finset Site) (a b c d l h : ℤ) : Prop where
  horizontal : span X Prod.fst a b
  vertical : span X Prod.snd c d
  diagonal : span X (fun z => z.1-z.2) l h

variable {X : Finset Site} {a b c d l h : ℤ} {z : Site}

theorem bounds_exist (ne : X.Nonempty) :
    ∃ a b c d l h, Bounds X a b c d l h := by
  obtain ⟨a,b,u⟩ := span_exists ne Prod.fst
  obtain ⟨c,d,v⟩ := span_exists ne Prod.snd
  obtain ⟨l,h,e⟩ := span_exists ne (fun z => z.1-z.2)
  exact ⟨a,b,c,d,l,h,u,v,e⟩

theorem Bounds.member (r : Bounds X a b c d l h) (hz : z ∈ X) :
    (a ≤ z.1 ∧ z.1 ≤ b) ∧ (c ≤ z.2 ∧ z.2 ≤ d) ∧ (l ≤ z.1-z.2 ∧ z.1-z.2 ≤ h) :=
  ⟨r.horizontal.1 z hz,r.vertical.1 z hz,r.diagonal.1 z hz⟩

theorem Bounds.fill (r : Bounds X a b c d l h) (s : Sharp X) (di : Diamond X)
    (hx : a ≤ z.1 ∧ z.1 ≤ b) (hy : c ≤ z.2 ∧ z.2 ≤ d)
    (hd : l ≤ z.1-z.2 ∧ z.1-z.2 ≤ h) : z ∈ X := by
  obtain ⟨pa,ha,ea⟩ := r.horizontal.2.1
  obtain ⟨pb,hb,eb⟩ := r.horizontal.2.2
  obtain ⟨pc,hc,ec⟩ := r.vertical.2.1
  obtain ⟨pd,he,ed⟩ := r.vertical.2.2
  obtain ⟨pl,hl,el⟩ := r.diagonal.2.1
  obtain ⟨ph,hh,eh⟩ := r.diagonal.2.2
  change pl.1 - pl.2 = l at el
  change ph.1 - ph.2 = h at eh
  apply (s.hull di).mpr
  intro u hu
  simp only [axes,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨pb,hb,by simp [proj]; omega⟩
  · exact ⟨pd,he,by simp [proj]; omega⟩
  · exact ⟨pl,hl,by simp [proj]; omega⟩
  · exact ⟨pa,ha,by simp [proj]; omega⟩
  · exact ⟨pc,hc,by simp [proj]; omega⟩
  exact ⟨ph,hh,by simp [proj]; omega⟩

theorem Bounds.no_inner (r : Bounds X a b c d l h) (s : Sharp X) (di : Diamond X)
    (x y : ℤ) (hx : a < x ∧ x < b) (hy : c < y ∧ y < d)
    (hd : l < x-y ∧ x-y < h) : False := by
  have mem : (x,y) ∈ X := r.fill s di ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ ⟨hd.1.le,hd.2.le⟩
  obtain ⟨u,hu,top⟩ := s.boundary di mem
  obtain ⟨pa,ha,ea⟩ := r.horizontal.2.1
  obtain ⟨pb,hb,eb⟩ := r.horizontal.2.2
  obtain ⟨pc,hc,ec⟩ := r.vertical.2.1
  obtain ⟨pd,he,ed⟩ := r.vertical.2.2
  obtain ⟨pl,hl,el⟩ := r.diagonal.2.1
  obtain ⟨ph,hh,eh⟩ := r.diagonal.2.2
  change pl.1 - pl.2 = l at el
  change ph.1 - ph.2 = h at eh
  simp only [axes,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · have := top pb hb; simp [proj] at this; omega
  · have := top pd he; simp [proj] at this; omega
  · have := top pl hl; simp [proj] at this; omega
  · have := top pa ha; simp [proj] at this; omega
  · have := top pc hc; simp [proj] at this; omega
  have := top ph hh
  simp [proj] at this
  omega

end TriAPX
