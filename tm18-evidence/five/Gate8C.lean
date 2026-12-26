import RegularGate
namespace SmallRun.Regular
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
theorem r8c0 : dead (revise (revise (revise (seed 4) 0 8) 4 12) 6 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r8c1 : dead (revise (revise (revise (seed 4) 0 8) 4 12) 6 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r8c2 : dead (revise (revise (revise (seed 4) 0 8) 4 12) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r8c3 : dead (revise (revise (revise (seed 4) 0 8) 4 12) 6 3) :=
  closeBlock _ (.show3 0x80800040002000a00148814810088100046800210 0x80800040002000a00148814810088100046800210 0x80800040002000a00148814810088100046800210) rfl (by decide +kernel)
theorem r8c4 : dead (revise (revise (revise (seed 4) 0 8) 4 12) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r8c5 : dead (revise (revise (revise (seed 4) 0 8) 4 12) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r8c6 : dead (revise (revise (revise (seed 4) 0 8) 4 12) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r8c7 : dead (revise (revise (revise (seed 4) 0 8) 4 12) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r8c8 : dead (revise (revise (revise (seed 4) 0 8) 4 12) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r8c9 : dead (revise (revise (revise (seed 4) 0 8) 4 12) 6 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r8ca : dead (revise (revise (revise (seed 4) 0 8) 4 12) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r8cb : dead (revise (revise (revise (seed 4) 0 8) 4 12) 6 11) :=
  closeBlock _ (.fork 469693 (.fork 424893 (.show3 0x4008000010000020000000080080000100000080100200000400009000002000002d1 0x80800040002000040404000210020000040000210 0x80800040002000040404000210020000040000210) (.show3 0x4008000010000020000000080080000100000080100200000400009000002000002d1 0x80800040002000040404000210020000040000210 0x80800040002000040404000210020000040000210)) (.fork 469949 (.show3 0x80800040002000040404000110020000040000210 0x80800040002000040404000110020000040000210 0x80800040002000040404000110020000040000210) (.fork 669117 (.show3 0x80800040002000040404000110020000040000210 0x80800040002000040404000110020000040000210 0x80800040002000040404000110020000040000210) (.show3 0x80800040002000e40424800110048000046800210 0x80800040002000e40424800110048000046800210 0x80800040002000e40424800110048000046800210)))) rfl (by decide +kernel)
theorem r8cc : dead (revise (revise (revise (seed 4) 0 8) 4 12) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r8cd : dead (revise (revise (revise (seed 4) 0 8) 4 12) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r8ce : dead (revise (revise (revise (seed 4) 0 8) 4 12) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r8cf : dead (revise (revise (revise (seed 4) 0 8) 4 12) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r8c : dead (revise (revise (seed 4) 0 8) 4 12) :=
  cases16 _ 6 (by decide) r8c0 r8c1 r8c2 r8c3 r8c4 r8c5 r8c6 r8c7 r8c8 r8c9 r8ca r8cb r8cc r8cd r8ce r8cf
#print axioms r8c
end SmallRun.Regular
