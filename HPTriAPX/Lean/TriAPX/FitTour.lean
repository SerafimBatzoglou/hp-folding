module
public import TriAPX.TourJoin

/-! Fill every fixed leg using the given dimensions. The only
assignment-dependent leg of the tour is the middle connector. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) (n : ℕ)

def outline : Outline where
  r := P.R
  k := P.K
  m := P.R/2
  e := P.portX
  a := c 0 P.k
  b := c 1 P.k
  p := c 2 P.k
  room := ⟨P.frame.1,(P.frameRoom 0).2.2,by omega,P.portRoom.1,P.portRoom.2,
    (P.frameRoom 0).1,(P.frameRoom 0).2.1,(P.frameRoom 1).1,(P.frameRoom 1).2.1,
    (P.frameRoom 2).1,(P.frameRoom 2).2.1⟩

theorem guardClock (M : Schedule P.k) (d : Fin 3) (b : Bool) :
    (M.start d (Patch.side d b) : ℤ)+(P.guardRow d b).len =
      (M.finish d (Patch.side d b) : ℤ) := by
  rw [P.guardLen,Schedule.finish,Int.natCast_add]

theorem pOutClock (M : Schedule P.k) :
    (M.p : ℤ)+(P.guardRow 2 true).len = ((M.finish 2 false) : ℤ) :=
  P.guardClock M 2 true

theorem aOutClock (M : Schedule P.k) :
    (M.a : ℤ)+(P.guardRow 0 true).len = ((M.finish 0 false) : ℤ) :=
  P.guardClock M 0 true

theorem bInClock (M : Schedule P.k) :
    (M.b : ℤ)+(P.guardRow 1 false).len = ((M.finish 1 false) : ℤ) :=
  P.guardClock M 1 false

theorem aInClock (M : Schedule P.k) :
    (M.ar : ℤ)+(P.guardRow 0 false).len = ((M.finish 0 true) : ℤ) :=
  P.guardClock M 0 false

theorem pInClock (M : Schedule P.k) :
    (M.pr : ℤ)+(P.guardRow 2 false).len = ((M.finish 2 true) : ℤ) :=
  P.guardClock M 2 false

theorem bOutClock (M : Schedule P.k) :
    (M.br : ℤ)+(P.guardRow 1 true).len = ((M.finish 1 true) : ℤ) :=
  P.guardClock M 1 true

theorem finishForm {k : ℕ} (M : Schedule k) :
    M.finish 2 false = M.p+(text 2 k).s ∧
    M.finish 2 true = M.pr+(text 2 k).s ∧
    M.finish 1 true = M.br+(text 1 k).s := ⟨rfl,rfl,rfl⟩

def centerLeg (M : Schedule P.k) :=
  Leg (M.finish 1 false) M.ar (-c 1 P.k,-(P.R-1)-P.K)
    (P.R/2+c 0 P.k,P.R-1+P.K) P.outline.core

def fill (G : P.centerLeg (P.anchors.schedule n)) :
    Tour P.outline (P.anchors.schedule n) where
  lead := ⟨P.incoming.path,P.incoming.start,P.incoming.finish,
    (zero_add _).trans (P.incomingClock n),fun m => P.incoming.sites m⟩
  pOut := by
    have e := P.northEnds 2 (by decide)
    rw [show P.rowX 2 = 0 from rfl,zero_add] at e
    refine ⟨P.guardRow 2 true,e.1,e.2.1,P.pOutClock (P.anchors.schedule n),?_⟩
    intro z m
    have u := P.northOuter 2 (by decide) m
    rw [show P.rowX 2 = 0 from rfl,zero_add] at u
    exact u
  bridge := ⟨P.overpass.path,P.overpass.start,P.overpass.finish,by
    rw [(finishForm _).1,Int.natCast_add,P.overheadClock],fun m => P.overpass.sites m⟩
  aOut := ⟨P.guardRow 0 true,(P.northEnds 0 (by decide)).1,
    (P.northEnds 0 (by decide)).2.1,P.aOutClock (P.anchors.schedule n),
    fun m => P.northOuter 0 (by decide) m⟩
  east := ⟨P.outwardWall,P.outwardEnds.1,P.outwardEnds.2,P.outwardClock n,
    fun m => P.outwardSites m⟩
  bIn := ⟨P.guardRow 1 false,P.southEnds.1,P.southEnds.2.1,
    P.bInClock (P.anchors.schedule n),fun m => P.southInner m⟩
  core := G
  aIn := ⟨P.guardRow 0 false,(P.northEnds 0 (by decide)).2.2.1,
    (P.northEnds 0 (by decide)).2.2.2,P.aInClock (P.anchors.schedule n),
    fun m => P.northInner 0 (by decide) m⟩
  west := ⟨P.returnWall,P.returnEnds.1,P.returnEnds.2,P.returnClock n,
    fun m => P.returnSites m⟩
  pIn := by
    have e := P.northEnds 2 (by decide)
    rw [show P.rowX 2 = 0 from rfl,zero_add] at e
    refine ⟨P.guardRow 2 false,e.2.2.1,e.2.2.2,P.pInClock (P.anchors.schedule n),?_⟩
    intro z m
    have u := P.northInner 2 (by decide) m
    rw [show P.rowX 2 = 0 from rfl,zero_add] at u
    exact u
  far := ⟨P.farWall,P.farEnds.1,P.farEnds.2,by
    rw [(finishForm _).2.1,Int.natCast_add,P.farClock],fun m => P.farSites m⟩
  bOut := ⟨P.guardRow 1 true,P.southEnds.2.2.1,P.southEnds.2.2.2,
    P.bOutClock (P.anchors.schedule n),fun m => P.southOuter m⟩
  last := ⟨P.outgoing.path,P.outgoing.start,P.outgoing.finish,by
    rw [(finishForm _).2.2,Int.natCast_add,P.outgoingClock],fun m => P.outgoing.sites m⟩

end TriAPX.Patch.Dimensions
