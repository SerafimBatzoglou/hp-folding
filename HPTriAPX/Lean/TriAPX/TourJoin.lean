module
public import TriAPX.TourClear

/-! Joining all thirteen legs preserves the absolute time of
each guard, each marker and each retained disk. -/
@[expose] public section
namespace TriAPX.Patch.Tour
variable {k : ℕ} {C : Outline} {M : Schedule k} (T : Tour C M)

def entry : Leg 0 (M.finish 2 false) (-C.e,C.r+2*C.k) (C.p,C.r+C.k) C.entry :=
  T.lead.join T.pOut C.entryJoint

def over : Leg (M.finish 2 false) (M.finish 0 false) (C.p,C.r+C.k) (C.m+C.a,C.r+C.k) C.over :=
  T.bridge.join T.aOut C.overJoint

def high : Leg 0 (M.finish 0 false) (-C.e,C.r+2*C.k) (C.m+C.a,C.r+C.k) C.high :=
  T.entry.join T.over C.highJoint

def down : Leg (M.finish 0 false) (M.finish 1 false) (C.m+C.a,C.r+C.k) (-C.b,-(C.r-1)-C.k) C.down :=
  T.east.join T.bIn C.downJoint

def front : Leg 0 (M.finish 1 false) (-C.e,C.r+2*C.k) (-C.b,-(C.r-1)-C.k) C.front :=
  T.high.join T.down C.frontJoint

def back : Leg M.ar M.pr (C.m+C.a,C.r-1+C.k) (C.p,C.r-1+C.k) C.back :=
  T.aIn.join T.west C.backJoint

def roof : Leg M.ar (M.finish 2 true) (C.m+C.a,C.r-1+C.k) (0,C.r-1+C.k) C.roof :=
  T.back.join T.pIn C.roofJoint

def inside : Leg (M.finish 1 false) (M.finish 2 true) (-C.b,-(C.r-1)-C.k) (0,C.r-1+C.k) C.inside :=
  T.core.join T.roof C.insideJoint

def low : Leg M.br M.s (-C.b,-C.r-C.k) (C.e,-C.r-2*C.k) C.low :=
  T.bOut.join T.last C.lowJoint

def exit : Leg (M.finish 2 true) M.s (0,C.r-1+C.k) (C.e,-C.r-2*C.k) C.exit :=
  T.far.join T.low C.exitJoint

def initial : Leg 0 (M.finish 2 true) (-C.e,C.r+2*C.k) (0,C.r-1+C.k) C.initial :=
  T.front.join T.inside C.initialJoint

def all : Leg 0 M.s (-C.e,C.r+2*C.k) (C.e,-C.r-2*C.k) C.all :=
  T.initial.join T.exit C.allJoint

variable {t : ℤ} {z : Site}

theorem readLead (m : T.lead.reads t z) : T.all.path.Shows t z :=
  T.all.zero (
    T.initial.left T.exit C.allJoint (
      T.front.left T.inside C.initialJoint (
      T.high.left T.down C.frontJoint (
      T.entry.left T.over C.highJoint (
      T.lead.left T.pOut C.entryJoint m)))))

theorem readPOut (m : T.pOut.reads t z) : T.all.path.Shows t z :=
  T.all.zero (
    T.initial.left T.exit C.allJoint (
      T.front.left T.inside C.initialJoint (
      T.high.left T.down C.frontJoint (
      T.entry.left T.over C.highJoint (
      T.lead.right T.pOut C.entryJoint m)))))

theorem readBridge (m : T.bridge.reads t z) : T.all.path.Shows t z :=
  T.all.zero (
    T.initial.left T.exit C.allJoint (
      T.front.left T.inside C.initialJoint (
      T.high.left T.down C.frontJoint (
      T.entry.right T.over C.highJoint (
      T.bridge.left T.aOut C.overJoint m)))))

theorem readAOut (m : T.aOut.reads t z) : T.all.path.Shows t z :=
  T.all.zero (
    T.initial.left T.exit C.allJoint (
      T.front.left T.inside C.initialJoint (
      T.high.left T.down C.frontJoint (
      T.entry.right T.over C.highJoint (
      T.bridge.right T.aOut C.overJoint m)))))

theorem readEast (m : T.east.reads t z) : T.all.path.Shows t z :=
  T.all.zero (
    T.initial.left T.exit C.allJoint (
      T.front.left T.inside C.initialJoint (
      T.high.right T.down C.frontJoint (
      T.east.left T.bIn C.downJoint m))))

theorem readBIn (m : T.bIn.reads t z) : T.all.path.Shows t z :=
  T.all.zero (
    T.initial.left T.exit C.allJoint (
      T.front.left T.inside C.initialJoint (
      T.high.right T.down C.frontJoint (
      T.east.right T.bIn C.downJoint m))))

theorem readCore (m : T.core.reads t z) : T.all.path.Shows t z :=
  T.all.zero (
    T.initial.left T.exit C.allJoint (
      T.front.right T.inside C.initialJoint (
      T.core.left T.roof C.insideJoint m)))

theorem readAIn (m : T.aIn.reads t z) : T.all.path.Shows t z :=
  T.all.zero (
    T.initial.left T.exit C.allJoint (
      T.front.right T.inside C.initialJoint (
      T.core.right T.roof C.insideJoint (
      T.back.left T.pIn C.roofJoint (
      T.aIn.left T.west C.backJoint m)))))

theorem readWest (m : T.west.reads t z) : T.all.path.Shows t z :=
  T.all.zero (
    T.initial.left T.exit C.allJoint (
      T.front.right T.inside C.initialJoint (
      T.core.right T.roof C.insideJoint (
      T.back.left T.pIn C.roofJoint (
      T.aIn.right T.west C.backJoint m)))))

theorem readPIn (m : T.pIn.reads t z) : T.all.path.Shows t z :=
  T.all.zero (
    T.initial.left T.exit C.allJoint (
      T.front.right T.inside C.initialJoint (
      T.core.right T.roof C.insideJoint (
      T.back.right T.pIn C.roofJoint m))))

theorem readFar (m : T.far.reads t z) : T.all.path.Shows t z :=
  T.all.zero (
    T.initial.right T.exit C.allJoint (
      T.far.left T.low C.exitJoint m))

theorem readBOut (m : T.bOut.reads t z) : T.all.path.Shows t z :=
  T.all.zero (
    T.initial.right T.exit C.allJoint (
      T.far.right T.low C.exitJoint (
      T.bOut.left T.last C.lowJoint m)))

theorem readLast (m : T.last.reads t z) : T.all.path.Shows t z :=
  T.all.zero (
    T.initial.right T.exit C.allJoint (
      T.far.right T.low C.exitJoint (
      T.bOut.right T.last C.lowJoint m)))

theorem length : T.all.path.len = (M.s : ℤ) :=
  (zero_add _).symm.trans T.all.clock

end TriAPX.Patch.Tour
