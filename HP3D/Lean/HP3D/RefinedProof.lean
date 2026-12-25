module

public import HP3D.RefinedStops77
public import HP3D.RefinedData14

/-! Combine the verified subtrees and apply the valid dictionary to all their leaves. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Refined

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem ok_v4294967296 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v8589934592 h) (ok_v8589934593 h)

theorem ok_v2147483648 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4294967296 h) (ok_v4294967297 h)

theorem ok_v1073741824 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2147483648 h) (ok_v2147483649 h)

theorem ok_v536870912 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v1073741824 h) (ok_v1073741825 h)

theorem ok_v268435456 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v536870912 h) (ok_v536870913 h)

theorem ok_v134217728 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v268435456 h) (ok_v268435457 h)

theorem ok_v67108864 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v134217728 h) (ok_v134217729 h)

theorem ok_v33554432 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v67108864 h) (ok_v67108865 h)

theorem ok_v16777216 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v33554432 h) (ok_v33554433 h)

theorem ok_v8388608 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v16777216 h) (ok_v16777217 h)

theorem ok_v4194304 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v8388608 h) (ok_v8388609 h)

theorem ok_v2097152 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4194304 h) (ok_v4194305 h)

theorem ok_v2097153 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v4194306 h) (ok_v4194307 h)

theorem ok_v1048576 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2097152 h) (ok_v2097153 h)

theorem ok_v33554495 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v67108990 h) (ok_v67108991 h)

theorem ok_v16777247 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v33554494 h) (ok_v33554495 h)

theorem ok_v8388623 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true] :=
  Covers.fork (by decide) (ok_v16777246 h) (ok_v16777247 h)

theorem ok_v4194311 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true] :=
  Covers.fork (by decide) (ok_v8388622 h) (ok_v8388623 h)

theorem ok_v2097155 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v4194310 h) (ok_v4194311 h)

theorem ok_v1048577 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v2097154 h) (ok_v2097155 h)

theorem ok_v524288 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v1048576 h) (ok_v1048577 h)

theorem ok_v17179934704 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v34359869408 h) (ok_v34359869409 h)

theorem ok_v8589967352 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v17179934704 h) (ok_v17179934705 h)

theorem ok_v4294983676 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v8589967352 h) (ok_v8589967353 h)

theorem ok_v2147491838 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v4294983676 h) (ok_v4294983677 h)

theorem ok_v34359869424 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v68719738848 h) (ok_v68719738849 h)

theorem ok_v17179934712 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v34359869424 h) (ok_v34359869425 h)

theorem ok_v8589967356 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v17179934712 h) (ok_v17179934713 h)

theorem ok_v4294983678 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v8589967356 h) (ok_v8589967357 h)

theorem ok_v2147491839 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v4294983678 h) (ok_v4294983679 h)

theorem ok_v1073745919 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v2147491838 h) (ok_v2147491839 h)

theorem ok_v536872959 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v1073745918 h) (ok_v1073745919 h)

theorem ok_v268436479 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v536872958 h) (ok_v536872959 h)

theorem ok_v134218239 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v268436478 h) (ok_v268436479 h)

theorem ok_v67109119 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v134218238 h) (ok_v134218239 h)

theorem ok_v33554559 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v67109118 h) (ok_v67109119 h)

theorem ok_v16777279 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v33554558 h) (ok_v33554559 h)

theorem ok_v8388639 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v16777278 h) (ok_v16777279 h)

theorem ok_v4194319 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true] :=
  Covers.fork (by decide) (ok_v8388638 h) (ok_v8388639 h)

theorem ok_v2097159 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true] :=
  Covers.fork (by decide) (ok_v4194318 h) (ok_v4194319 h)

theorem ok_v1048579 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v2097158 h) (ok_v2097159 h)

theorem ok_v524289 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v1048578 h) (ok_v1048579 h)

theorem ok_v262144 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v524288 h) (ok_v524289 h)

theorem ok_v8590000112 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v17180000224 h) (ok_v17180000225 h)

theorem ok_v4295000056 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v8590000112 h) (ok_v8590000113 h)

theorem ok_v2147500028 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v4295000056 h) (ok_v4295000057 h)

theorem ok_v1073750014 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v2147500028 h) (ok_v2147500029 h)

theorem ok_v536875007 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v1073750014 h) (ok_v1073750015 h)

theorem ok_v268437503 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v536875006 h) (ok_v536875007 h)

theorem ok_v134218751 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v268437502 h) (ok_v268437503 h)

theorem ok_v67109375 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v134218750 h) (ok_v134218751 h)

theorem ok_v33554687 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v67109374 h) (ok_v67109375 h)

theorem ok_v16777343 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v33554686 h) (ok_v33554687 h)

theorem ok_v8388671 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v16777342 h) (ok_v16777343 h)

theorem ok_v4194335 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v8388670 h) (ok_v8388671 h)

theorem ok_v2097167 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true] :=
  Covers.fork (by decide) (ok_v4194334 h) (ok_v4194335 h)

theorem ok_v1048583 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true] :=
  Covers.fork (by decide) (ok_v2097166 h) (ok_v2097167 h)

theorem ok_v524291 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v1048582 h) (ok_v1048583 h)

theorem ok_v262145 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v524290 h) (ok_v524291 h)

theorem ok_v131072 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v262144 h) (ok_v262145 h)

theorem ok_v4295032816 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v8590065632 h) (ok_v8590065633 h)

theorem ok_v2147516408 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v4295032816 h) (ok_v4295032817 h)

theorem ok_v1073758204 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v2147516408 h) (ok_v2147516409 h)

theorem ok_v536879102 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v1073758204 h) (ok_v1073758205 h)

theorem ok_v268439551 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v536879102 h) (ok_v536879103 h)

theorem ok_v134219775 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v268439550 h) (ok_v268439551 h)

theorem ok_v67109887 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v134219774 h) (ok_v134219775 h)

theorem ok_v33554943 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v67109886 h) (ok_v67109887 h)

theorem ok_v16777471 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v33554942 h) (ok_v33554943 h)

theorem ok_v8388735 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v16777470 h) (ok_v16777471 h)

theorem ok_v4194367 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v8388734 h) (ok_v8388735 h)

theorem ok_v2097183 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v4194366 h) (ok_v4194367 h)

theorem ok_v1048591 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true] :=
  Covers.fork (by decide) (ok_v2097182 h) (ok_v2097183 h)

theorem ok_v524295 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true] :=
  Covers.fork (by decide) (ok_v1048590 h) (ok_v1048591 h)

theorem ok_v262147 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v524294 h) (ok_v524295 h)

theorem ok_v131073 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v262146 h) (ok_v262147 h)

theorem ok_v65536 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v131072 h) (ok_v131073 h)

theorem ok_v4295098336 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v8590196672 h) (ok_v8590196673 h)

theorem ok_v2147549168 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4295098336 h) (ok_v4295098337 h)

theorem ok_v1073774584 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v2147549168 h) (ok_v2147549169 h)

theorem ok_v536887292 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v1073774584 h) (ok_v1073774585 h)

theorem ok_v268443646 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v536887292 h) (ok_v536887293 h)

theorem ok_v134221823 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v268443646 h) (ok_v268443647 h)

theorem ok_v67110911 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v134221822 h) (ok_v134221823 h)

theorem ok_v33555455 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v67110910 h) (ok_v67110911 h)

theorem ok_v16777727 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v33555454 h) (ok_v33555455 h)

theorem ok_v8388863 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v16777726 h) (ok_v16777727 h)

theorem ok_v4194431 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v8388862 h) (ok_v8388863 h)

theorem ok_v2097215 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v4194430 h) (ok_v4194431 h)

theorem ok_v1048607 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v2097214 h) (ok_v2097215 h)

theorem ok_v524303 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true] :=
  Covers.fork (by decide) (ok_v1048606 h) (ok_v1048607 h)

theorem ok_v262151 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true] :=
  Covers.fork (by decide) (ok_v524302 h) (ok_v524303 h)

theorem ok_v131075 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v262150 h) (ok_v262151 h)

theorem ok_v65537 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v131074 h) (ok_v131075 h)

theorem ok_v32768 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v65536 h) (ok_v65537 h)

theorem ok_v1073807344 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2147614688 h) (ok_v2147614689 h)

theorem ok_v536903672 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v1073807344 h) (ok_v1073807345 h)

theorem ok_v268451836 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v536903672 h) (ok_v536903673 h)

theorem ok_v134225918 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v268451836 h) (ok_v268451837 h)

theorem ok_v8590458816 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v17180917632 h) (ok_v17180917633 h)

theorem ok_v4295229408 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v8590458816 h) (ok_v8590458817 h)

theorem ok_v4295229409 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v8590458818 h) (ok_v8590458819 h)

theorem ok_v2147614704 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4295229408 h) (ok_v4295229409 h)

theorem ok_v1073807352 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v2147614704 h) (ok_v2147614705 h)

theorem ok_v536903676 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v1073807352 h) (ok_v1073807353 h)

theorem ok_v268451838 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v536903676 h) (ok_v536903677 h)

theorem ok_v4398314930176 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v8796629860352 h) (ok_v8796629860353 h)

theorem ok_v2199157465088 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4398314930176 h) (ok_v4398314930177 h)

theorem ok_v1099578732544 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2199157465088 h) (ok_v2199157465089 h)

theorem ok_v549789366272 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v1099578732544 h) (ok_v1099578732545 h)

theorem ok_v274894683136 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v549789366272 h) (ok_v549789366273 h)

theorem ok_v4503874488532976 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v9007748977065952 h) (ok_v9007748977065953 h)

theorem ok_v2251937244266488 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v4503874488532976 h) (ok_v4503874488532977 h)

theorem ok_v1125968622133244 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v2251937244266488 h) (ok_v2251937244266489 h)

theorem ok_v562984311066622 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v1125968622133244 h) (ok_v1125968622133245 h)

theorem ok_v1152991869064443904 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2305983738128887808 h) (ok_v2305983738128887809 h)

theorem ok_v576495934532221952 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v1152991869064443904 h) (ok_v1152991869064443905 h)

theorem ok_v288247967266110976 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v576495934532221952 h) (ok_v576495934532221953 h)

theorem ok_v144123983633055488 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v288247967266110976 h) (ok_v288247967266110977 h)

theorem ok_v72061991816527744 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v144123983633055488 h) (ok_v144123983633055489 h)

theorem ok_v36030995908263872 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v72061991816527744 h) (ok_v72061991816527745 h)

theorem ok_v18015497954131936 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v36030995908263872 h) (ok_v36030995908263873 h)

theorem ok_v18015497954131937 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v36030995908263874 h) (ok_v36030995908263875 h)

theorem ok_v9007748977065968 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v18015497954131936 h) (ok_v18015497954131937 h)

theorem ok_v4503874488532984 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v9007748977065968 h) (ok_v9007748977065969 h)

theorem ok_v2251937244266492 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v4503874488532984 h) (ok_v4503874488532985 h)

theorem ok_v1125968622133246 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v2251937244266492 h) (ok_v2251937244266493 h)

theorem ok_v562984311066623 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v1125968622133246 h) (ok_v1125968622133247 h)

theorem ok_v281492155533311 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v562984311066622 h) (ok_v562984311066623 h)

theorem ok_v140746077766655 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v281492155533310 h) (ok_v281492155533311 h)

theorem ok_v70373038883327 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v140746077766654 h) (ok_v140746077766655 h)

theorem ok_v35186519441663 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v70373038883326 h) (ok_v70373038883327 h)

theorem ok_v17593259720831 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v35186519441662 h) (ok_v35186519441663 h)

theorem ok_v8796629860415 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v17593259720830 h) (ok_v17593259720831 h)

theorem ok_v4398314930207 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v8796629860414 h) (ok_v8796629860415 h)

theorem ok_v2199157465103 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true] :=
  Covers.fork (by decide) (ok_v4398314930206 h) (ok_v4398314930207 h)

theorem ok_v1099578732551 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true] :=
  Covers.fork (by decide) (ok_v2199157465102 h) (ok_v2199157465103 h)

theorem ok_v549789366275 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v1099578732550 h) (ok_v1099578732551 h)

theorem ok_v274894683137 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v549789366274 h) (ok_v549789366275 h)

theorem ok_v137447341568 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v274894683136 h) (ok_v274894683137 h)

theorem ok_v4503874488565729 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v9007748977131458 h) (ok_v9007748977131459 h)

theorem ok_v2251937244282864 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4503874488565728 h) (ok_v4503874488565729 h)

theorem ok_v1125968622141432 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v2251937244282864 h) (ok_v2251937244282865 h)

theorem ok_v562984311070716 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v1125968622141432 h) (ok_v1125968622141433 h)

theorem ok_v281492155535358 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v562984311070716 h) (ok_v562984311070717 h)

theorem ok_v140746077767679 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v281492155535358 h) (ok_v281492155535359 h)

theorem ok_v70373038883839 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v140746077767678 h) (ok_v140746077767679 h)

theorem ok_v35186519441919 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v70373038883838 h) (ok_v70373038883839 h)

theorem ok_v17593259720959 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v35186519441918 h) (ok_v35186519441919 h)

theorem ok_v8796629860479 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v17593259720958 h) (ok_v17593259720959 h)

theorem ok_v4398314930239 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v8796629860478 h) (ok_v8796629860479 h)

theorem ok_v2199157465119 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v4398314930238 h) (ok_v4398314930239 h)

theorem ok_v1099578732559 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true] :=
  Covers.fork (by decide) (ok_v2199157465118 h) (ok_v2199157465119 h)

theorem ok_v549789366279 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true] :=
  Covers.fork (by decide) (ok_v1099578732558 h) (ok_v1099578732559 h)

theorem ok_v274894683139 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v549789366278 h) (ok_v549789366279 h)

theorem ok_v137447341569 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v274894683138 h) (ok_v274894683139 h)

theorem ok_v68723670784 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v137447341568 h) (ok_v137447341569 h)

theorem ok_v68723670785 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v137447341570 h) (ok_v137447341571 h)

theorem ok_v34361835392 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v68723670784 h) (ok_v68723670785 h)

theorem ok_v1099578732576 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2199157465152 h) (ok_v2199157465153 h)

theorem ok_v549789366288 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v1099578732576 h) (ok_v1099578732577 h)

theorem ok_v274894683144 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true,false,false,false] :=
  Covers.fork (by decide) (ok_v549789366288 h) (ok_v549789366289 h)

theorem ok_v137447341572 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true,false,false] :=
  Covers.fork (by decide) (ok_v274894683144 h) (ok_v274894683145 h)

theorem ok_v68723670786 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true,false] :=
  Covers.fork (by decide) (ok_v137447341572 h) (ok_v137447341573 h)

theorem ok_v34361835393 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v68723670786 h) (ok_v68723670787 h)

theorem ok_v17180917696 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v34361835392 h) (ok_v34361835393 h)

theorem ok_v1099578732608 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2199157465216 h) (ok_v2199157465217 h)

theorem ok_v549789366304 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v1099578732608 h) (ok_v1099578732609 h)

theorem ok_v274894683152 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v549789366304 h) (ok_v549789366305 h)

theorem ok_v137447341576 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true,false,false,false] :=
  Covers.fork (by decide) (ok_v274894683152 h) (ok_v274894683153 h)

theorem ok_v68723670788 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true,false,false] :=
  Covers.fork (by decide) (ok_v137447341576 h) (ok_v137447341577 h)

theorem ok_v34361835394 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true,false] :=
  Covers.fork (by decide) (ok_v68723670788 h) (ok_v68723670789 h)

theorem ok_v17180917697 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v34361835394 h) (ok_v34361835395 h)

theorem ok_v8590458848 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v17180917696 h) (ok_v17180917697 h)

theorem ok_v4398314930688 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v8796629861376 h) (ok_v8796629861377 h)

theorem ok_v2199157465344 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4398314930688 h) (ok_v4398314930689 h)

theorem ok_v1099578732672 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2199157465344 h) (ok_v2199157465345 h)

theorem ok_v549789366336 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v1099578732672 h) (ok_v1099578732673 h)

theorem ok_v274894683168 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v549789366336 h) (ok_v549789366337 h)

theorem ok_v137447341584 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v274894683168 h) (ok_v274894683169 h)

theorem ok_v68723670792 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false,false,false] :=
  Covers.fork (by decide) (ok_v137447341584 h) (ok_v137447341585 h)

theorem ok_v34361835396 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false,false] :=
  Covers.fork (by decide) (ok_v68723670792 h) (ok_v68723670793 h)

theorem ok_v17180917698 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false] :=
  Covers.fork (by decide) (ok_v34361835396 h) (ok_v34361835397 h)

theorem ok_v8590458849 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v17180917698 h) (ok_v17180917699 h)

theorem ok_v4295229424 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v8590458848 h) (ok_v8590458849 h)

theorem ok_v2147614712 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v4295229424 h) (ok_v4295229425 h)

theorem ok_v1073807356 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v2147614712 h) (ok_v2147614713 h)

theorem ok_v536903678 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v1073807356 h) (ok_v1073807357 h)

theorem ok_v4503874496888832 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v9007748993777664 h) (ok_v9007748993777665 h)

theorem ok_v2251937248444416 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4503874496888832 h) (ok_v4503874496888833 h)

theorem ok_v1125968624222208 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2251937248444416 h) (ok_v2251937248444417 h)

theorem ok_v562984312111104 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v1125968624222208 h) (ok_v1125968624222209 h)

theorem ok_v281492156055552 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v562984312111104 h) (ok_v562984312111105 h)

theorem ok_v140746078027776 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v281492156055552 h) (ok_v281492156055553 h)

theorem ok_v70373039013888 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v140746078027776 h) (ok_v140746078027777 h)

theorem ok_v35186519506944 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v70373039013888 h) (ok_v70373039013889 h)

theorem ok_v17593259753472 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v35186519506944 h) (ok_v35186519506945 h)

theorem ok_v8796629876736 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v17593259753472 h) (ok_v17593259753473 h)

theorem ok_v4398314938368 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v8796629876736 h) (ok_v8796629876737 h)

theorem ok_v2199157469184 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4398314938368 h) (ok_v4398314938369 h)

theorem ok_v2199157469185 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v4398314938370 h) (ok_v4398314938371 h)

theorem ok_v1099578734592 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2199157469184 h) (ok_v2199157469185 h)

theorem ok_v1099578734593 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v2199157469186 h) (ok_v2199157469187 h)

theorem ok_v549789367296 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v1099578734592 h) (ok_v1099578734593 h)

theorem ok_v1099578734595 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v2199157469190 h) (ok_v2199157469191 h)

theorem ok_v549789367297 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v1099578734594 h) (ok_v1099578734595 h)

theorem ok_v274894683648 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v549789367296 h) (ok_v549789367297 h)

theorem ok_v549789367299 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v1099578734598 h) (ok_v1099578734599 h)

theorem ok_v274894683649 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v549789367298 h) (ok_v549789367299 h)

theorem ok_v137447341824 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v274894683648 h) (ok_v274894683649 h)

theorem ok_v137447341825 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v274894683650 h) (ok_v274894683651 h)

theorem ok_v68723670912 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v137447341824 h) (ok_v137447341825 h)

theorem ok_v68723670913 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v137447341826 h) (ok_v137447341827 h)

theorem ok_v34361835456 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v68723670912 h) (ok_v68723670913 h)

theorem ok_v34361835457 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v68723670914 h) (ok_v68723670915 h)

theorem ok_v17180917728 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v34361835456 h) (ok_v34361835457 h)

theorem ok_v17180917729 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v34361835458 h) (ok_v34361835459 h)

theorem ok_v8590458864 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v17180917728 h) (ok_v17180917729 h)

theorem ok_v4295229432 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v8590458864 h) (ok_v8590458865 h)

theorem ok_v2147614716 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v4295229432 h) (ok_v4295229433 h)

theorem ok_v1073807358 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v2147614716 h) (ok_v2147614717 h)

theorem ok_v536903679 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v1073807358 h) (ok_v1073807359 h)

theorem ok_v268451839 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v536903678 h) (ok_v536903679 h)

theorem ok_v134225919 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v268451838 h) (ok_v268451839 h)

theorem ok_v67112959 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v134225918 h) (ok_v134225919 h)

theorem ok_v33556479 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v67112958 h) (ok_v67112959 h)

theorem ok_v16778239 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v33556478 h) (ok_v33556479 h)

theorem ok_v8389119 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v16778238 h) (ok_v16778239 h)

theorem ok_v4194559 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v8389118 h) (ok_v8389119 h)

theorem ok_v2097279 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v4194558 h) (ok_v4194559 h)

theorem ok_v1048639 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v2097278 h) (ok_v2097279 h)

theorem ok_v524319 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v1048638 h) (ok_v1048639 h)

theorem ok_v262159 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true] :=
  Covers.fork (by decide) (ok_v524318 h) (ok_v524319 h)

theorem ok_v131079 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true] :=
  Covers.fork (by decide) (ok_v262158 h) (ok_v262159 h)

theorem ok_v65539 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v131078 h) (ok_v131079 h)

theorem ok_v32769 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v65538 h) (ok_v65539 h)

theorem ok_v16384 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v32768 h) (ok_v32769 h)

theorem ok_v1073872864 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2147745728 h) (ok_v2147745729 h)

theorem ok_v536936432 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v1073872864 h) (ok_v1073872865 h)

theorem ok_v268468216 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v536936432 h) (ok_v536936433 h)

theorem ok_v134234108 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v268468216 h) (ok_v268468217 h)

theorem ok_v67117054 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v134234108 h) (ok_v134234109 h)

theorem ok_v8590983040 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v17181966080 h) (ok_v17181966081 h)

theorem ok_v4295491520 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v8590983040 h) (ok_v8590983041 h)

theorem ok_v2147745760 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4295491520 h) (ok_v4295491521 h)

theorem ok_v2147745761 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v4295491522 h) (ok_v4295491523 h)

theorem ok_v1073872880 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2147745760 h) (ok_v2147745761 h)

theorem ok_v536936440 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v1073872880 h) (ok_v1073872881 h)

theorem ok_v268468220 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v536936440 h) (ok_v536936441 h)

theorem ok_v134234110 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v268468220 h) (ok_v268468221 h)

theorem ok_v8797166698496 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v17594333396992 h) (ok_v17594333396993 h)

theorem ok_v4398583349248 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v8797166698496 h) (ok_v8797166698497 h)

theorem ok_v2199291674624 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4398583349248 h) (ok_v4398583349249 h)

theorem ok_v1099645837312 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2199291674624 h) (ok_v2199291674625 h)

theorem ok_v549822918656 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v1099645837312 h) (ok_v1099645837313 h)

theorem ok_v274911459328 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v549822918656 h) (ok_v549822918657 h)

theorem ok_v137455729664 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v274911459328 h) (ok_v274911459329 h)

theorem ok_v2252074674847728 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4504149349695456 h) (ok_v4504149349695457 h)

theorem ok_v1126037337423864 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v2252074674847728 h) (ok_v2252074674847729 h)

theorem ok_v563018668711932 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v1126037337423864 h) (ok_v1126037337423865 h)

theorem ok_v281509334355966 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v563018668711932 h) (ok_v563018668711933 h)

theorem ok_v140754667177983 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v281509334355966 h) (ok_v281509334355967 h)

theorem ok_v70377333588991 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v140754667177982 h) (ok_v140754667177983 h)

theorem ok_v35188666794495 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v70377333588990 h) (ok_v70377333588991 h)

theorem ok_v17594333397247 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v35188666794494 h) (ok_v35188666794495 h)

theorem ok_v8797166698623 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v17594333397246 h) (ok_v17594333397247 h)

theorem ok_v4398583349311 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v8797166698622 h) (ok_v8797166698623 h)

theorem ok_v2199291674655 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v4398583349310 h) (ok_v4398583349311 h)

theorem ok_v1099645837327 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true] :=
  Covers.fork (by decide) (ok_v2199291674654 h) (ok_v2199291674655 h)

theorem ok_v549822918663 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true] :=
  Covers.fork (by decide) (ok_v1099645837326 h) (ok_v1099645837327 h)

theorem ok_v274911459331 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v549822918662 h) (ok_v549822918663 h)

theorem ok_v137455729665 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v274911459330 h) (ok_v274911459331 h)

theorem ok_v68727864832 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v137455729664 h) (ok_v137455729665 h)

theorem ok_v2252074674880481 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v4504149349760962 h) (ok_v4504149349760963 h)

theorem ok_v1126037337440240 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2252074674880480 h) (ok_v2252074674880481 h)

theorem ok_v563018668720120 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v1126037337440240 h) (ok_v1126037337440241 h)

theorem ok_v281509334360060 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v563018668720120 h) (ok_v563018668720121 h)

theorem ok_v140754667180030 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v281509334360060 h) (ok_v281509334360061 h)

theorem ok_v70377333590015 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v140754667180030 h) (ok_v140754667180031 h)

theorem ok_v35188666795007 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v70377333590014 h) (ok_v70377333590015 h)

theorem ok_v17594333397503 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v35188666795006 h) (ok_v35188666795007 h)

theorem ok_v8797166698751 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v17594333397502 h) (ok_v17594333397503 h)

theorem ok_v4398583349375 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v8797166698750 h) (ok_v8797166698751 h)

theorem ok_v2199291674687 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v4398583349374 h) (ok_v4398583349375 h)

theorem ok_v1099645837343 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v2199291674686 h) (ok_v2199291674687 h)

theorem ok_v549822918671 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true] :=
  Covers.fork (by decide) (ok_v1099645837342 h) (ok_v1099645837343 h)

theorem ok_v274911459335 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true] :=
  Covers.fork (by decide) (ok_v549822918670 h) (ok_v549822918671 h)

theorem ok_v137455729667 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v274911459334 h) (ok_v274911459335 h)

theorem ok_v68727864833 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v137455729666 h) (ok_v137455729667 h)

theorem ok_v34363932416 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v68727864832 h) (ok_v68727864833 h)

theorem ok_v34363932417 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v68727864834 h) (ok_v68727864835 h)

theorem ok_v17181966208 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v34363932416 h) (ok_v34363932417 h)

theorem ok_v17181966209 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v34363932418 h) (ok_v34363932419 h)

theorem ok_v8590983104 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v17181966208 h) (ok_v17181966209 h)

theorem ok_v8590983105 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v17181966210 h) (ok_v17181966211 h)

theorem ok_v4295491552 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v8590983104 h) (ok_v8590983105 h)

theorem ok_v4295491553 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v8590983106 h) (ok_v8590983107 h)

theorem ok_v2147745776 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4295491552 h) (ok_v4295491553 h)

theorem ok_v1073872888 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v2147745776 h) (ok_v2147745777 h)

theorem ok_v536936444 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v1073872888 h) (ok_v1073872889 h)

theorem ok_v268468222 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v536936444 h) (ok_v536936445 h)

theorem ok_v134234111 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v268468222 h) (ok_v268468223 h)

theorem ok_v67117055 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v134234110 h) (ok_v134234111 h)

theorem ok_v33558527 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v67117054 h) (ok_v67117055 h)

theorem ok_v16779263 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v33558526 h) (ok_v33558527 h)

theorem ok_v8389631 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v16779262 h) (ok_v16779263 h)

theorem ok_v4194815 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v8389630 h) (ok_v8389631 h)

theorem ok_v2097407 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v4194814 h) (ok_v4194815 h)

theorem ok_v1048703 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v2097406 h) (ok_v2097407 h)

theorem ok_v524351 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v1048702 h) (ok_v1048703 h)

theorem ok_v262175 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v524350 h) (ok_v524351 h)

theorem ok_v131087 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true] :=
  Covers.fork (by decide) (ok_v262174 h) (ok_v262175 h)

theorem ok_v65543 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true] :=
  Covers.fork (by decide) (ok_v131086 h) (ok_v131087 h)

theorem ok_v32771 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v65542 h) (ok_v65543 h)

theorem ok_v16385 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v32770 h) (ok_v32771 h)

theorem ok_v8192 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v16384 h) (ok_v16385 h)

theorem ok_v268500976 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v537001952 h) (ok_v537001953 h)

theorem ok_v134250488 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v268500976 h) (ok_v268500977 h)

theorem ok_v67125244 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v134250488 h) (ok_v134250489 h)

theorem ok_v33562622 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v67125244 h) (ok_v67125245 h)

theorem ok_v16781311 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v33562622 h) (ok_v33562623 h)

theorem ok_v8390655 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v16781310 h) (ok_v16781311 h)

theorem ok_v4195327 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v8390654 h) (ok_v8390655 h)

theorem ok_v2097663 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v4195326 h) (ok_v4195327 h)

theorem ok_v1048831 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v2097662 h) (ok_v2097663 h)

theorem ok_v524415 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v1048830 h) (ok_v1048831 h)

theorem ok_v262207 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v524414 h) (ok_v524415 h)

theorem ok_v131103 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v262206 h) (ok_v262207 h)

theorem ok_v65551 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true] :=
  Covers.fork (by decide) (ok_v131102 h) (ok_v131103 h)

theorem ok_v32775 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true] :=
  Covers.fork (by decide) (ok_v65550 h) (ok_v65551 h)

theorem ok_v16387 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v32774 h) (ok_v32775 h)

theorem ok_v8193 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v16386 h) (ok_v16387 h)

theorem ok_v4096 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v8192 h) (ok_v8193 h)

theorem ok_v32783 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,true,true,true,true] :=
  Covers.fork (by decide) (ok_v65566 h) (ok_v65567 h)

theorem ok_v16391 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,true,true,true] :=
  Covers.fork (by decide) (ok_v32782 h) (ok_v32783 h)

theorem ok_v8195 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v16390 h) (ok_v16391 h)

theorem ok_v4097 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v8194 h) (ok_v8195 h)

theorem ok_v2048 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4096 h) (ok_v4097 h)

theorem ok_v16392 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,false,false,false] :=
  Covers.fork (by decide) (ok_v32784 h) (ok_v32785 h)

theorem ok_v8196 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,false,false] :=
  Covers.fork (by decide) (ok_v16392 h) (ok_v16393 h)

theorem ok_v4098 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,false] :=
  Covers.fork (by decide) (ok_v8196 h) (ok_v8197 h)

theorem ok_v1074790144 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2149580288 h) (ok_v2149580289 h)

theorem ok_v537395072 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v1074790144 h) (ok_v1074790145 h)

theorem ok_v268697536 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v537395072 h) (ok_v537395073 h)

theorem ok_v134348768 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v268697536 h) (ok_v268697537 h)

theorem ok_v67174384 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v134348768 h) (ok_v134348769 h)

theorem ok_v33587192 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v67174384 h) (ok_v67174385 h)

theorem ok_v16793596 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v33587192 h) (ok_v33587193 h)

theorem ok_v8396798 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v16793596 h) (ok_v16793597 h)

theorem ok_v4198399 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v8396798 h) (ok_v8396799 h)

theorem ok_v2099199 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v4198398 h) (ok_v4198399 h)

theorem ok_v1049599 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v2099198 h) (ok_v2099199 h)

theorem ok_v524799 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v1049598 h) (ok_v1049599 h)

theorem ok_v262399 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v524798 h) (ok_v524799 h)

theorem ok_v131199 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v262398 h) (ok_v262399 h)

theorem ok_v65599 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v131198 h) (ok_v131199 h)

theorem ok_v32799 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v65598 h) (ok_v65599 h)

theorem ok_v16399 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true,true] :=
  Covers.fork (by decide) (ok_v32798 h) (ok_v32799 h)

theorem ok_v8199 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true,true] :=
  Covers.fork (by decide) (ok_v16398 h) (ok_v16399 h)

theorem ok_v4099 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v8198 h) (ok_v8199 h)

theorem ok_v2049 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v4098 h) (ok_v4099 h)

theorem ok_v1024 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2048 h) (ok_v2049 h)

theorem ok_v16400 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v32800 h) (ok_v32801 h)

theorem ok_v8200 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,false,false,false] :=
  Covers.fork (by decide) (ok_v16400 h) (ok_v16401 h)

theorem ok_v4100 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,false,false] :=
  Covers.fork (by decide) (ok_v8200 h) (ok_v8201 h)

theorem ok_v2050 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,false] :=
  Covers.fork (by decide) (ok_v4100 h) (ok_v4101 h)

theorem ok_v16809968 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v33619936 h) (ok_v33619937 h)

theorem ok_v8404984 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false] :=
  Covers.fork (by decide) (ok_v16809968 h) (ok_v16809969 h)

theorem ok_v4202492 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false,false] :=
  Covers.fork (by decide) (ok_v8404984 h) (ok_v8404985 h)

theorem ok_v2101246 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,false] :=
  Covers.fork (by decide) (ok_v4202492 h) (ok_v4202493 h)

theorem ok_v1050623 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v2101246 h) (ok_v2101247 h)

theorem ok_v525311 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v1050622 h) (ok_v1050623 h)

theorem ok_v262655 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v525310 h) (ok_v525311 h)

theorem ok_v131327 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v262654 h) (ok_v262655 h)

theorem ok_v65663 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v131326 h) (ok_v131327 h)

theorem ok_v32831 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v65662 h) (ok_v65663 h)

theorem ok_v16415 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v32830 h) (ok_v32831 h)

theorem ok_v8207 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,true,true,true] :=
  Covers.fork (by decide) (ok_v16414 h) (ok_v16415 h)

theorem ok_v4103 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,true,true] :=
  Covers.fork (by decide) (ok_v8206 h) (ok_v8207 h)

theorem ok_v2051 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v4102 h) (ok_v4103 h)

theorem ok_v1025 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v2050 h) (ok_v2051 h)

theorem ok_v512 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v1024 h) (ok_v1025 h)

theorem ok_v4104 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,true,false,false,false] :=
  Covers.fork (by decide) (ok_v8208 h) (ok_v8209 h)

theorem ok_v2052 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,true,false,false] :=
  Covers.fork (by decide) (ok_v4104 h) (ok_v4105 h)

theorem ok_v1026 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,true,false] :=
  Covers.fork (by decide) (ok_v2052 h) (ok_v2053 h)

theorem ok_v8223 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,true,true,true,true,true] :=
  Covers.fork (by decide) (ok_v16446 h) (ok_v16447 h)

theorem ok_v4111 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,true,true,true,true] :=
  Covers.fork (by decide) (ok_v8222 h) (ok_v8223 h)

theorem ok_v2055 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,true,true,true] :=
  Covers.fork (by decide) (ok_v4110 h) (ok_v4111 h)

theorem ok_v1027 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,true,true] :=
  Covers.fork (by decide) (ok_v2054 h) (ok_v2055 h)

theorem ok_v513 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v1026 h) (ok_v1027 h)

theorem ok_v256 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v512 h) (ok_v513 h)

theorem ok_v16448 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,true,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v32896 h) (ok_v32897 h)

theorem ok_v8224 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,true,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v16448 h) (ok_v16449 h)

theorem ok_v4112 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v8224 h) (ok_v8225 h)

theorem ok_v2056 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,true,false,false,false] :=
  Covers.fork (by decide) (ok_v4112 h) (ok_v4113 h)

theorem ok_v1028 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,true,false,false] :=
  Covers.fork (by decide) (ok_v2056 h) (ok_v2057 h)

theorem ok_v514 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,true,false] :=
  Covers.fork (by decide) (ok_v1028 h) (ok_v1029 h)

theorem ok_v257 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v514 h) (ok_v515 h)

theorem ok_v128 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v256 h) (ok_v257 h)

theorem ok_v16512 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,true,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v33024 h) (ok_v33025 h)

theorem ok_v8256 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,true,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v16512 h) (ok_v16513 h)

theorem ok_v4128 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,true,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v8256 h) (ok_v8257 h)

theorem ok_v2064 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4128 h) (ok_v4129 h)

theorem ok_v1032 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,true,false,false,false] :=
  Covers.fork (by decide) (ok_v2064 h) (ok_v2065 h)

theorem ok_v516 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,true,false,false] :=
  Covers.fork (by decide) (ok_v1032 h) (ok_v1033 h)

theorem ok_v258 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,true,false] :=
  Covers.fork (by decide) (ok_v516 h) (ok_v517 h)

theorem ok_v129 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v258 h) (ok_v259 h)

theorem ok_v64 (h : Valid book 0 5392) : Covers [false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v128 h) (ok_v129 h)

theorem ok_v2080 (h : Valid book 0 5392) : Covers [false,false,false,false,false,true,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4160 h) (ok_v4161 h)

theorem ok_v1040 (h : Valid book 0 5392) : Covers [false,false,false,false,false,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2080 h) (ok_v2081 h)

theorem ok_v520 (h : Valid book 0 5392) : Covers [false,false,false,false,false,true,false,false,false] :=
  Covers.fork (by decide) (ok_v1040 h) (ok_v1041 h)

theorem ok_v260 (h : Valid book 0 5392) : Covers [false,false,false,false,false,true,false,false] :=
  Covers.fork (by decide) (ok_v520 h) (ok_v521 h)

theorem ok_v130 (h : Valid book 0 5392) : Covers [false,false,false,false,false,true,false] :=
  Covers.fork (by decide) (ok_v260 h) (ok_v261 h)

theorem ok_v65 (h : Valid book 0 5392) : Covers [false,false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v130 h) (ok_v131 h)

theorem ok_v32 (h : Valid book 0 5392) : Covers [false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v64 h) (ok_v65 h)

theorem ok_v33792 (h : Valid book 0 5392) : Covers [false,false,false,false,true,false,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v67584 h) (ok_v67585 h)

theorem ok_v16896 (h : Valid book 0 5392) : Covers [false,false,false,false,true,false,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v33792 h) (ok_v33793 h)

theorem ok_v8448 (h : Valid book 0 5392) : Covers [false,false,false,false,true,false,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v16896 h) (ok_v16897 h)

theorem ok_v4224 (h : Valid book 0 5392) : Covers [false,false,false,false,true,false,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v8448 h) (ok_v8449 h)

theorem ok_v2112 (h : Valid book 0 5392) : Covers [false,false,false,false,true,false,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v4224 h) (ok_v4225 h)

theorem ok_v1056 (h : Valid book 0 5392) : Covers [false,false,false,false,true,false,false,false,false,false] :=
  Covers.fork (by decide) (ok_v2112 h) (ok_v2113 h)

theorem ok_v528 (h : Valid book 0 5392) : Covers [false,false,false,false,true,false,false,false,false] :=
  Covers.fork (by decide) (ok_v1056 h) (ok_v1057 h)

theorem ok_v264 (h : Valid book 0 5392) : Covers [false,false,false,false,true,false,false,false] :=
  Covers.fork (by decide) (ok_v528 h) (ok_v529 h)

theorem ok_v132 (h : Valid book 0 5392) : Covers [false,false,false,false,true,false,false] :=
  Covers.fork (by decide) (ok_v264 h) (ok_v265 h)

theorem ok_v66 (h : Valid book 0 5392) : Covers [false,false,false,false,true,false] :=
  Covers.fork (by decide) (ok_v132 h) (ok_v133 h)

theorem ok_v33 (h : Valid book 0 5392) : Covers [false,false,false,false,true] :=
  Covers.fork (by decide) (ok_v66 h) (ok_v67 h)

theorem ok_v16 (h : Valid book 0 5392) : Covers [false,false,false,false] :=
  Covers.fork (by decide) (ok_v32 h) (ok_v33 h)

theorem ok_v8 (h : Valid book 0 5392) : Covers [false,false,false] :=
  Covers.fork (by decide) (ok_v16 h) (ok_v17 h)

theorem ok_v4 (h : Valid book 0 5392) : Covers [false,false] :=
  Covers.fork (by decide) (ok_v8 h) (ok_v9 h)

theorem ok_v2 (h : Valid book 0 5392) : Covers [false] :=
  Covers.fork (by decide) (ok_v4 h) (ok_v5 h)

theorem ok_v1 (h : Valid book 0 5392) : Covers [] :=
  Covers.fork (by decide) (ok_v2 h) (ok_v3 h)

theorem paid : Affine.Paid 35 := (empty (ok_v1 through5392)).paid

end HP3D.Profile.Runs.Strip.Detour.Library.Refined
