module

public import CubicHP.ClockRead

/-! Decode an entire packet comparison on three actual lists.
    This module starts at the gate-by-gate comparison, before phase
    and orientation have been inferred. -/
@[expose] public section
namespace CubicHP

structure DataWindow (M w : ℕ) where
  side : Side
  x : Name M w
  y : Name M w
  start : ℕ
  rev : Bool

variable {M w : ℕ} {d e : DataWindow M w} {A C : Name M w} {p u v : Fin M}

def DataWindow.reads (d : DataWindow M w) (t q : ℕ) :=
  (data d.side d.x d.y).gates[readSlot w d.start d.rev t]? = some q

def DataWindow.atPacket (d : DataWindow M w) (u : Fin M) :=
  d.rev = false ∧ d.start = K w*u.val

def DataWindow.synchronized (d : DataWindow M w) :=
  ∀ t < K w, ∃ q, d.reads t q ∧ nominal q = tick w t

theorem DataWindow.align (pos : 0 < w) (h : d.synchronized) : ∃ u, d.atPacket u := by
  have hclk : ∀ t < K w, tick w (readSlot w d.start d.rev t) = tick w t := by
    intro t lt
    obtain ⟨q,hq,eq⟩ := h t lt
    exact (data_clock hq).symm.trans eq
  obtain ⟨dir,phase⟩ := clock_alignment pos _ _ hclk
  obtain ⟨q,hq,_⟩ := h 0 (K_pos w)
  simp only [reads,readSlot,dir,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hq
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hq
  rw [data_length] at lt
  obtain ⟨u,eq⟩ := locate_packet lt
  rw [phase,Nat.add_zero] at eq
  exact ⟨u,dir,eq⟩

def DataWindow.req (d : DataWindow M w) (u : Fin M) (j : Fin w) : Request :=
  ⟨d.side,d.x u j,d.y u j⟩

theorem DataWindow.fire (hd : d.atPacket u) (j : Fin w) (k : Fin 6)
    {q : ℕ} (hq : d.reads (slot j k) q) :
    firesAt q = (dataHit (d.req u j) k).toNat := by
  simp only [reads,readSlot,hd.1,hd.2,Bool.false_eq_true,↓reduceIte,data_slot,Option.some.injEq] at hq
  rw [← hq,req]
  cases dataHit ⟨d.side,d.x u j,d.y u j⟩ k <;> decide

def supplyPlan (A C : Name M w) :=
  schedule fun i j k => supplyHit (A i j) (C i j) k

def Compares (A C : Name M w) (p : Fin M) (d e : DataWindow M w) :=
  ∀ t < K w, ∃ a q r, (supplyPlan A C)[K w*p.val+t]? = some a ∧
    d.reads t q ∧ e.reads t r ∧ nominal q = a.width ∧ nominal r = a.width ∧
    firesAt q + firesAt r = a.hit.toNat

theorem Compares.sync (h : Compares A C p d e) : d.synchronized ∧ e.synchronized := by
  constructor <;> intro t lt <;> obtain ⟨a,q,r,idx,hq,hr,s,l,_⟩ := h t lt
  · exact ⟨q,hq,s.trans (nominal_packet _ p lt idx)⟩
  · exact ⟨r,hr,l.trans (nominal_packet _ p lt idx)⟩

theorem Compares.partition (h : Compares A C p d e)
    (hd : d.atPacket u) (he : e.atPacket v) (j : Fin w) :
    Partition (A p j) (C p j) (d.req u j) (e.req v j) := by
  intro k
  obtain ⟨a,q,r,idx,hq,hr,_,_,hits⟩ := h _ (slot_lt j k)
  rw [supplyPlan,schedule_at p (slot_lt j k),packet_slot] at idx
  obtain rfl := Option.some.inj idx
  rwa [DataWindow.fire hd j k hq,DataWindow.fire he j k hr] at hits

def PacketMatch (A C : Name M w) (p : Fin M) (d : DataWindow M w) (u : Fin M)
    (e : DataWindow M w) (v : Fin M) :=
  d.side = .AB ∧ e.side = .BC ∧ d.x u = A p ∧ d.y u = e.x v ∧ e.y v = C p

theorem match_of_bits
    (h : ∀ j, Aligned (A p j) (C p j) (d.req u j) (e.req v j))
    (pos : 0 < w) : PacketMatch A C p d u e v :=
  ⟨(h ⟨0,pos⟩).1,(h ⟨0,pos⟩).2.1,funext fun j => (h j).2.2.1,
   funext fun j => (h j).2.2.2.1,funext fun j => (h j).2.2.2.2⟩

/-- The schedule determines both phases, both orientations, one
    ordering of the strands for the whole packet, and the three
    packetwise equalities. It does not identify absolute packet numbers. -/
theorem Compares.decode (pos : 0 < w) (h : Compares A C p d e) :
    ∃ u v, d.atPacket u ∧ e.atPacket v ∧
      (PacketMatch A C p d u e v ∨ PacketMatch A C p e v d u) := by
  obtain ⟨u,hd⟩ := DataWindow.align pos h.sync.1
  obtain ⟨v,he⟩ := DataWindow.align pos h.sync.2
  refine ⟨u,v,hd,he,?_⟩
  have bits := fun j => (slots_iff ..).mp (h.partition hd he j)
  by_cases side : d.side = .AB
  · left
    apply match_of_bits _ pos
    intro j
    refine (bits j).resolve_right fun bad => ?_
    exact Side.noConfusion (side.symm.trans bad.2.1)
  · right
    exact match_of_bits (fun j => (bits j).resolve_left fun bad => side bad.1) pos

end CubicHP
