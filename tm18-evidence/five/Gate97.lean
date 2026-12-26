import RegularGate
namespace SmallRun.Regular
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
theorem r9700 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9701 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9702 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9703 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) 1 3) :=
  closeBlock _ (.fork 199992 (.show3 0x10080001000020000400090804820240840028100080000254 0x4008000010000020000000080080000100000820040880204200000821002000002d1 0x2080008b22b0502c400016800198) (.show3 0x80800040002000d101a1024110014100040000210 0x80800040002000d101a1024110014100040000210 0x80800040002000d101a1024110014100040000210)) rfl (by decide +kernel)
theorem r9704 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9705 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9706 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9707 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9708 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9709 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r970a : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r970b : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r970c : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r970d : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) 1 13) :=
  closeBlock _ (.show3 0x1000201008800080210040201008800080100400008000226b 0x800800000400000200000e00040010020e00100e00e00100040010020800000010e0000408822320 0x800800000400000200000e00040010020e00100e00e00100040010020800000010e0000408822320) rfl (by decide +kernel)
theorem r970e : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r970f : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r970 : dead (revise (revise (revise (seed 4) 0 9) 4 7) 3 0) :=
  cases16 _ 1 (by decide) r9700 r9701 r9702 r9703 r9704 r9705 r9706 r9707 r9708 r9709 r970a r970b r970c r970d r970e r970f
theorem r9710 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9711 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9712 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97130 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97131 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97132 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97133 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97134 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 4) :=
  closeBlock _ (.fork 201959 (.fork 201870 (.show3 0x80800040002000080201020110010100040000210 0x80800040002000080201020110010100040000210 0x80800040002000080201020110010100040000210) (.fork 201902 (.show3 0x80800040002000081101020110010100040000210 0x80800040002000081101020110010100040000210 0x4008000010000020000000080080000100000300040080200200000801002000002d1) (.show3 0x80800040002000080401020110010100040000210 0x80800040002000080401020110010100040000210 0x80800040002000080401020110010100040000210))) (.fork 201960 (.show3 0x80800040002000020801020110010100040000210 0x80800040002000020801020110010100040000210 0x80800040002000020801020110010100040000210) (.fork 201962 (.show3 0x80800040002000110801020110010100040000210 0x80800040002000110801020110010100040000210 0x80800040002000110801020110010100040000210) (.show3 0x80800040002000040801020110010100040000210 0x80800040002000040801020110010100040000210 0x80800040002000040801020110010100040000210)))) rfl (by decide +kernel)
theorem r971350 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971351 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) 7 1) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000e23c4388020e200008871002000002d1 0x208000480a30500c400012800198 0x4008000010000020000000080080000100000220040080200200000801002000002d1) rfl (by decide +kernel)
theorem r971352 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971353 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971354 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) 7 4) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100001e23c4388020e200008871002000002d1 0x208000880a30500c400012800198 0x208000880a30500c400012800198) rfl (by decide +kernel)
theorem r971355 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971356 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971357 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) 7 7) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000004020388020e200008871002000002d1 0x208008f70a30500c400016800198 0x4008000010000020000000080080000100000240200080200200000801002000002d1) rfl (by decide +kernel)
theorem r971358 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) 7 8) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100001e2020388020e200008871002000002d1 0x208001370a30500c400016800198 0x4008000010000020000000080080000100000220200080200200000801002000002d1) rfl (by decide +kernel)
theorem r971359 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97135a : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) 7 10) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000008020388020e200008871002000002d1 0x20800d370a30500c400016800198 0x4008000010000020000000080080000100000280200080200200000801002000002d1) rfl (by decide +kernel)
theorem r97135b : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97135c : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) 7 12) :=
  closeBlock _ (.fork 202060 (.show3 0x4008000010000020000000080080000100001e21c4388020e200008871002000002d1 0x208002010a30500c400016800198 0x4008000010000020000000080080000100000220040080200200000801002000002d1) (.show3 0x4008000010000020000000080080000100001e23c4388020e200008871002000002d1 0x208002020a30500c400012800198 0x208002020a30500c400012800198)) rfl (by decide +kernel)
theorem r97135d : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97135e : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) 7 14) :=
  closeBlock _ (.fork 202126 (.show3 0x400800001000002000000008008000010000010008388020e200008871002000002d1 0x20800de30a30500c400016800198 0x4008000010000020000000080080000100000300080080200200000801002000002d1) (.fork 202158 (.show3 0x4008000010000020000000080080000100000103c4388020e200008871002000002d1 0x20800dc40a30500c400016800198 0x4008000010000020000000080080000100000300040080200200000801002000002d1) (.show3 0x400800001000002000000008008000010000010010388020e200008871002000002d1 0x20800df40a30500c400016800198 0x4008000010000020000000080080000100000300100080200200000801002000002d1))) rfl (by decide +kernel)
theorem r97135f : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97135 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 5) :=
  cases16 _ 7 (by decide) r971350 r971351 r971352 r971353 r971354 r971355 r971356 r971357 r971358 r971359 r97135a r97135b r97135c r97135d r97135e r97135f
theorem r97136 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 6) :=
  closeBlock _ (.fork 202471 (.fork 202382 (.show3 0x80800040002000080202020110010100040000210 0x80800040002000080202020110010100040000210 0x80800040002000080202020110010100040000210) (.fork 202414 (.show3 0x80800040002000081002020110010100040000210 0x80800040002000081002020110010100040000210 0x4008000010000020000000080080000100000300000100200200000801002000002d1) (.show3 0x80800040002000080402020110010100040000210 0x80800040002000080402020110010100040000210 0x80800040002000080402020110010100040000210))) (.fork 202472 (.show3 0x80800040002000020802020110010100040000210 0x80800040002000020802020110010100040000210 0x80800040002000020802020110010100040000210) (.fork 202474 (.show3 0x80800040002000100802020110010100040000210 0x80800040002000100802020110010100040000210 0x80800040002000100802020110010100040000210) (.show3 0x80800040002000040802020110010100040000210 0x80800040002000040802020110010100040000210 0x4008000010000020000000080080000100000280200100200200000801002000002d1)))) rfl (by decide +kernel)
theorem r97137 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97138 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97139 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 9) :=
  closeBlock _ (.fork 203239 (.fork 203150 (.show3 0x80800040002000080201020110010100040000210 0x80800040002000080201020110010100040000210 0x80800040002000080201020110010100040000210) (.fork 203182 (.show3 0x80800040002000081101020110010100040000210 0x80800040002000081101020110010100040000210 0x4008000010000020000000080080000100000300040080200200000801002000002d1) (.show3 0x80800040002000080401020110010100040000210 0x80800040002000080401020110010100040000210 0x80800040002000080401020110010100040000210))) (.fork 203240 (.show3 0x80800040002000020801020110010100040000210 0x80800040002000020801020110010100040000210 0x80800040002000020801020110010100040000210) (.fork 203242 (.show3 0x80800040002000110801020110010100040000210 0x80800040002000110801020110010100040000210 0x80800040002000110801020110010100040000210) (.show3 0x80800040002000040801020110010100040000210 0x80800040002000040801020110010100040000210 0x80800040002000040801020110010100040000210)))) rfl (by decide +kernel)
theorem r9713a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9713b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9713c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9713d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 13) :=
  closeBlock _ (.fork 204204 (.show3 0x100020101144008028804200110088080011040000a080226b 0x100080000010000002000000400000080000010000000001000400000010084022002000800000202100800000353 0x4008000010000020000000080080000100000241041080200200000841002000002d1) (.show3 0x400800001000002000000008008000010000004010388020e200008871002000002d1 0x4008000010000020000000080080000100000040102880208200000861002000002d1 0x4008000010000020000000080080000100000240101080200200000841002000002d1)) rfl (by decide +kernel)
theorem r9713e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 14) :=
  closeBlock _ (.show3 0x80800040002000010408020110010100040000210 0x80800040002000010408020110010100040000210 0x80800040002000010408020110010100040000210) rfl (by decide +kernel)
theorem r9713f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9713 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 3) :=
  cases16 _ 5 (by decide) r97130 r97131 r97132 r97133 r97134 r97135 r97136 r97137 r97138 r97139 r9713a r9713b r9713c r9713d r9713e r9713f
theorem r9714 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9715 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9716 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9717 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9718 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9719 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971a : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971b : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 11) :=
  closeBlock _ (.show3 0x80800040002000040c08020c10040c00040000210 0x80800040002000040c08020c10040c00040000210 0x80800040002000040c08020c10040c00040000210) rfl (by decide +kernel)
theorem r971c : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 12) :=
  closeBlock _ (.fork 793330 (.show3 0x80800040002000040404020410020400040000210 0x80800040002000040404020410020400040000210 0x80800040002000040404020410020400040000210) (.show3 0x80800040002000010804020d100d0d00040000210 0x80800040002000010804020d100d0d00040000210 0x80800040002000010804020d100d0d00040000210)) rfl (by decide +kernel)
theorem r971d : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 13) :=
  closeBlock _ (.fork 856760 (.show3 0x4008000010000020000000080080000100000e2010008020e200038871002000002d1 0x4008000010000020000000080080000100000e2010088020e200038871002000002d1 0x2080008bae805020400016800198) (.show3 0x4008000010000020000000080080000100000e2010008020e200038871002000002d1 0x4008000010000020000000080080000100000e2010088020e200038871002000002d1 0x4008000010000020000000080080000100000e2010008020c200030861002000002d1)) rfl (by decide +kernel)
theorem r971e : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 14) :=
  closeBlock _ (.fork 923743 (.show3 0x80800040002000012909020910080900040000210 0x80800040002000012909020910080900040000210 0x80800040002000012909020910080900040000210) (.fork 924255 (.show3 0x400800001000002000000008008000010000010120000020d00000c068002000002d1 0x8080004000200008a81002c81008e800044800210 0x4008000010000020000000080080000100000301e0000020f000004078002000002d1) (.show3 0x80800040002000082c04020c10080c00040000210 0x80800040002000082c04020c10080c00040000210 0x80800040002000082c04020c10080c00040000210))) rfl (by decide +kernel)
theorem r971f0 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971f1 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) 7 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971f2 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971f3 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971f4 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971f5 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971f6 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971f7 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971f8 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971f9 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971fa : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971fb : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971fc : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971fd : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971fe : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971ff : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r971f : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) 1 15) :=
  cases16 _ 7 (by decide) r971f0 r971f1 r971f2 r971f3 r971f4 r971f5 r971f6 r971f7 r971f8 r971f9 r971fa r971fb r971fc r971fd r971fe r971ff
theorem r971 : dead (revise (revise (revise (seed 4) 0 9) 4 7) 3 1) :=
  cases16 _ 1 (by decide) r9710 r9711 r9712 r9713 r9714 r9715 r9716 r9717 r9718 r9719 r971a r971b r971c r971d r971e r971f
theorem r972 : dead (revise (revise (revise (seed 4) 0 9) 4 7) 3 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97300 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97301 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97302 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97303 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97304 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97305 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97306 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97307 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97308 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97309 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9730a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9730b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9730c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9730d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) 1 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9730e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) 1 14) :=
  closeBlock _ (.fork 929893 (.fork 929847 (.show3 0x2008000000801006400050040004082010064080400900400016e8022a8 0x800800000400000200000008010010020010100008e08200010e180200100000080100044c822320 0x208000a1074850d0400016800198) (.show3 0x1002000402400080280042000402400080080400008000226b 0x2008000010001004400050090004900010064000400100400010a0022a8 0x100080000010000002000000400000080000010000000001000400000090007ff60020008000011fbb00804800353)) (.fork 929895 (.show3 0x808000400020002802eb02011008e900040800210 0x10008000001000000200000040000008000001000000000100040000004000bff60020008000011fa900800800353 0x808000400020002802eb02011008e900040800210) (.show3 0x1000080000000100000000200000000400000000800000001000000000000100004000000000100008000400020000800000011fb3900100000bfe7600200008000000210001108008802463 0x2008000000040004000010080004800000060000400000400010a0022a8 0x10008000001000000200000000020008000001000000200000040000009000bff60020008000011dfb00800800352))) rfl (by decide +kernel)
theorem r9730f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9730 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 0) :=
  cases16 _ 1 (by decide) r97300 r97301 r97302 r97303 r97304 r97305 r97306 r97307 r97308 r97309 r9730a r9730b r9730c r9730d r9730e r9730f
theorem r97310 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97311 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97312 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97313 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97314 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97315 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97316 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97317 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97318 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97319 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9731a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9731b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9731c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) 1 12) :=
  closeBlock _ (.fork 799138 (.fork 799034 (.show3 0x4008000010000020000000080080000100000080043980200200039873002000002d1 0x4008000010000020000000080080000100000080043980200200031863002000002d1 0x4008000010000020000000080080000100000280040180200200001803002000002d1) (.show3 0x4008000010000020000000080080000100000080043980200200039873002000002d1 0x4008000010000020000000080080000100000080043980200200031863002000002d1 0x4008000010000020000000080080000100000280040180200200001803002000002d1)) (.fork 799210 (.show3 0x4008000010000020000000080080000100000020103980200200039873002000002d1 0x4008000010000020000000080080000100000020103980200200031863002000002d1 0x4008000010000020000000080080000100000220100180200200001803002000002d1) (.show3 0x8080004000200004080f0201100a0f00040000210 0x4008000010000020000000080080000100000080203f8020020000507f002000002d1 0x4008000010000020000000080080000100000280203f8020020000507f002000002d1))) rfl (by decide +kernel)
theorem r9731d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) 1 13) :=
  closeBlock _ (.fork 864686 (.fork 864684 (.show3 0x80800040002000e004c0020110c08100040800210 0x80800040002000e004c0020110c08100040800210 0x80800040002000e004c0020110c08100040800210) (.show3 0x4008000010000020000000080080000100000040103880200200038871002000002d1 0x4008000010000020000000080080000100000040103880200200038871002000002d1 0x4008000010000020000000080080000100000240103080200200030861002000002d1)) (.fork 864743 (.show3 0x80800040002000080408020110080900040000210 0x80800040002000080408020110080900040000210 0x80800040002000080408020110080900040000210) (.show3 0x4008000010000020000000080080000100000040203980200200009873002000002d1 0x4008000010000020000000080080000100000040202980200200001823002000002d1 0x80800040002000020803020110030300040000210))) rfl (by decide +kernel)
theorem r9731e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) 1 14) :=
  closeBlock _ (.show3 0x8080004000200004120c020110080d00040000210 0x4008000010000020000000080080000100000080083e0020020000407d002000002d1 0x4008000010000020000000080080000100000280083e0020020000407d002000002d1) rfl (by decide +kernel)
theorem r9731f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) 1 15) :=
  closeBlock _ (.show3 0x8080004000200004080c020110080d00040000210 0x8080004000200004080c020110080d00040000210 0x8080004000200004080c020110080d00040000210) rfl (by decide +kernel)
theorem r9731 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 1) :=
  cases16 _ 1 (by decide) r97310 r97311 r97312 r97313 r97314 r97315 r97316 r97317 r97318 r97319 r9731a r9731b r9731c r9731d r9731e r9731f
theorem r97320 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97321 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97322 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97323 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97324 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97325 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97326 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97327 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97328 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97329 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9732a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9732b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9732c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9732d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) 1 13) :=
  closeBlock _ (.fork 864901 (.fork 864857 (.fork 864854 (.show3 0x80800040002000e0c001020110c0c100044800210 0x80800040002000e0c001020110c0c100044800210 0x80800040002000e0c001020110c0c100044800210) (.show3 0x20800c02cb2c9020400012800198 0x4008000010000020000000080080000100000040040880200200000821002000002d1 0x4008000010000020000000080080000100000241840080200200030861002000002d1)) (.fork 864897 (.show3 0x80800040002000c1e001020110c0c100044800210 0x80800040002000c1e001020110c0c100044800210 0x80800040002000c1e001020110c0c100044800210) (.fork 864900 (.show3 0x80800040002000e0f101020110e0e100044800210 0x80800040002000e0f101020110e0e100044800210 0x80800040002000e0f101020110e0e100044800210) (.show3 0x80800040002000e1f101020110e0e100044800210 0x80800040002000e1f101020110e0e100044800210 0x80800040002000e1f101020110e0e100044800210)))) (.fork 864909 (.fork 864902 (.show3 0x80800040002000e0f101020110e0e100044800210 0x80800040002000e0f101020110e0e100044800210 0x80800040002000e0f101020110e0e100044800210) (.fork 864905 (.show3 0x4008000010000020000000080080000100000041c40080200200038871002000002d1 0x4008000010000020000000080080000100000041840880200200020861002000002d1 0x4008000010000020000000080080000100000241840080200200030861002000002d1) (.show3 0x80800040002000e1f101020110e0e100044800210 0x80800040002000e1f101020110e0e100044800210 0x80800040002000e1f101020110e0e100044800210))) (.fork 864910 (.show3 0x80800040002000e0f101020110e0e100044800210 0x80800040002000e0f101020110e0e100044800210 0x80800040002000e0f101020110e0e100044800210) (.fork 864917 (.show3 0x4008000010000020000000080080000100000101e4008020020003c079002000002d1 0x4008000010000020000000080080000100000101a40880200200024069002000002d1 0x4008000010000020000000080080000100000301e4008020020003c079002000002d1) (.show3 0x80800040002000e0c101020110c0c100044800210 0x80800040002000e0c101020110c0c100044800210 0x80800040002000e0c101020110c0c100044800210))))) rfl (by decide +kernel)
theorem r9732e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) 1 14) :=
  closeBlock _ (.fork 930328 (.show3 0x4008000010000020000000080080000100000040e8008020020000c019002000002d1 0x80800040002000020a01020110080900040000210 0x80800040002000020a01020110080900040000210) (.fork 930330 (.show3 0x4008000010000020000000080080000100000320e4008020020000c019002000002d1 0x4008000010000020000000080080000100000521a40880200200004029002000002d1 0x4008000010000020000000080080000100000320640080200200004009002000002d1) (.show3 0x80800040002000040c01020110080900040000210 0x80800040002000040c01020110080900040000210 0x80800040002000040c01020110080900040000210))) rfl (by decide +kernel)
theorem r9732f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9732 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 2) :=
  cases16 _ 1 (by decide) r97320 r97321 r97322 r97323 r97324 r97325 r97326 r97327 r97328 r97329 r9732a r9732b r9732c r9732d r9732e r9732f
theorem r9733 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 3) :=
  closeBlock _ (.show3 0x8080004000200001f101020110e0e100044800210 0x8080004000200001f101020110e0e100044800210 0x8080004000200001f101020110e0e100044800210) rfl (by decide +kernel)
theorem r9734 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97350 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97351 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97352 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97353 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97354 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97355 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97356 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97357 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97358 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97359 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9735a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9735b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9735c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) 1 12) :=
  closeBlock _ (.fork 800049 (.fork 800030 (.show3 0x10000804043a08000100408004400819002104000080002269 0x208000410ab0d020400016800198 0x4008000010000020000000080080000100000220040080200200000801002000002d1) (.show3 0x808000400020000880a0020110804100044000210 0x808000400020000880a0020110804100044000210 0x808000400020000880a0020110804100044000210)) (.fork 800129 (.show3 0x10000840043a080001004080c8400819002104000080002269 0x208000430ab0d020400016800198 0x4008000010000020000000080080000100000220040080200200000801002000002d1) (.fork 800177 (.show3 0x808000400020008090a0020110804100044000210 0x808000400020008090a0020110804100044000210 0x808000400020008090a0020110804100044000210) (.show3 0x10000840043a080001004080e8400819002104000080002269 0x2080004b0ab0d020400016800198 0x4008000010000020000000080080000100000260100180200200001803002000002d1)))) rfl (by decide +kernel)
theorem r9735d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) 1 13) :=
  closeBlock _ (.fork 865682 (.fork 865665 (.show3 0x80800040002000010221020110014100040000210 0x80800040002000010221020110014100040000210 0x80800040002000010221020110014100040000210) (.show3 0x80800040002000e090e0020110e0c100044800210 0x80800040002000e090e0020110e0c100044800210 0x80800040002000e090e0020110e0c100044800210)) (.fork 865697 (.show3 0x808000400020000141a0020110804100040000210 0x808000400020000141a0020110804100040000210 0x808000400020000141a0020110804100040000210) (.fork 865708 (.show3 0x80800040002000e004e0020110e0c100040800210 0x80800040002000e004e0020110e0c100040800210 0x80800040002000e004e0020110e0c100040800210) (.show3 0x4008000010000020000000080080000100000040100880200200008831002000002d1 0x208002300aa29020400016800198 0x4008000010000020000000080080000100000240101080200200010861002000002d1)))) rfl (by decide +kernel)
theorem r9735e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) 1 14) :=
  closeBlock _ (.show3 0x10004004043219000200404040403219002a84000080002269 0x208002010a71d014400016800198 0x10084004043219000200404040403219002a8400008000226b) rfl (by decide +kernel)
theorem r9735f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) 1 15) :=
  closeBlock _ (.fork 996638 (.show3 0x104044a5030400008000159 0x208002010aa29020400016800198 0x10084004042a0400010040404040081500010400008000226b) (.show3 0x4008000010000020000000080080000100000101e00c0020020000c029002000002d1 0x20800d810a209088400016800198 0x4008000010000020000000080080000100000300e00400200200004019002000002d1)) rfl (by decide +kernel)
theorem r9735 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 5) :=
  cases16 _ 1 (by decide) r97350 r97351 r97352 r97353 r97354 r97355 r97356 r97357 r97358 r97359 r9735a r9735b r9735c r9735d r9735e r9735f
theorem r9736 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9737 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9738 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97390 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97391 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97392 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97393 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 3) :=
  closeBlock _ (.fork 211431 (.fork 211342 (.show3 0x80800040002000080201020110010100040000210 0x80800040002000080201020110010100040000210 0x80800040002000080201020110010100040000210) (.fork 211374 (.show3 0x80800040002000081101020110010100040000210 0x80800040002000081101020110010100040000210 0x4008000010000020000000080080000100000300040080200200000801002000002d1) (.show3 0x80800040002000080401020110010100040000210 0x80800040002000080401020110010100040000210 0x80800040002000080401020110010100040000210))) (.fork 211432 (.show3 0x80800040002000020801020110010100040000210 0x80800040002000020801020110010100040000210 0x80800040002000020801020110010100040000210) (.fork 211434 (.show3 0x80800040002000110801020110010100040000210 0x80800040002000110801020110010100040000210 0x80800040002000110801020110010100040000210) (.show3 0x80800040002000040801020110010100040000210 0x80800040002000040801020110010100040000210 0x80800040002000040801020110010100040000210)))) rfl (by decide +kernel)
theorem r97394 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97395 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97396 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973970 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973971 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) 7 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973972 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) 7 2) :=
  closeBlock _ (.fork 473474 (.fork 473410 (.fork 473378 (.fork 473362 (.show3 0x80800040002000011303020110020300040000210 0x40080000100000200000000800800001000000238c3980200200001063002000002d1 0x40080000100000200000000800800001000002200c0180200200001003002000002d1) (.show3 0x80800040002000010303020110020300040000210 0x40080000100000200000000800800001000000210c3980200200001063002000002d1 0x40080000100000200000000800800001000002200c0180200200001003002000002d1)) (.fork 473394 (.show3 0x80800040002000010103020110020300040000210 0x4008000010000020000000080080000100000020043980200200001063002000002d1 0x4008000010000020000000080080000100000220040180200200001003002000002d1) (.show3 0x80800040002000010103020110020300040000210 0x4008000010000020000000080080000100000020043980200200001063002000002d1 0x4008000010000020000000080080000100000220040180200200001003002000002d1))) (.fork 473442 (.fork 473426 (.show3 0x80800040002000010303020110020300040000210 0x40080000100000200000000800800001000000218c3980200200001063002000002d1 0x40080000100000200000000800800001000002200c0180200200001003002000002d1) (.show3 0x80800040002000012203020110020300040000210 0x4008000010000020000000080080000100000020083980200200001063002000002d1 0x4008000010000020000000080080000100000220080180200200001003002000002d1)) (.fork 473458 (.show3 0x80800040002000010203020110020300040000210 0x4008000010000020000000080080000100000020083980200200001063002000002d1 0x4008000010000020000000080080000100000220080180200200001003002000002d1) (.show3 0x80800040002000010203020110020300040000210 0x4008000010000020000000080080000100000020083980200200001063002000002d1 0x4008000010000020000000080080000100000220080180200200001003002000002d1)))) (.fork 473538 (.fork 473506 (.fork 473490 (.show3 0x80800040002000011303020110020300040000210 0x40080000100000200000000800800001000000238c3980200200001063002000002d1 0x40080000100000200000000800800001000002200c0180200200001003002000002d1) (.show3 0x80800040002000010303020110020300040000210 0x40080000100000200000000800800001000000218c3980200200001063002000002d1 0x40080000100000200000000800800001000002200c0180200200001003002000002d1)) (.fork 473522 (.show3 0x80800040002000010403020110020300040000210 0x4008000010000020000000080080000100000020103980200200001063002000002d1 0x4008000010000020000000080080000100000220100180200200001003002000002d1) (.show3 0x80800040002000010403020110020300040000210 0x4008000010000020000000080080000100000020103980200200001063002000002d1 0x4008000010000020000000080080000100000220100180200200001003002000002d1))) (.fork 473570 (.fork 473554 (.show3 0x80800040002000011303020110020300040000210 0x40080000100000200000000800800001000000238c3980200200001063002000002d1 0x40080000100000200000000800800001000002200c0180200200001003002000002d1) (.show3 0x80800040002000010303020110020300040000210 0x40080000100000200000000800800001000000200c3980200200001063002000002d1 0x40080000100000200000000800800001000002218c0180200200001003002000002d1)) (.fork 473586 (.show3 0x80800040002000010803020110020300040000210 0x4008000010000020000000080080000100000020203980200200001063002000002d1 0x4008000010000020000000080080000100000220200180200200001003002000002d1) (.show3 0x80800040002000010803020110020300040000210 0x4008000010000020000000080080000100000020203980200200001063002000002d1 0x4008000010000020000000080080000100000220200180200200001003002000002d1))))) rfl (by decide +kernel)
theorem r973973 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973974 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973975 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973976 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973977 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) 7 7) :=
  closeBlock _ (.show3 0x80800040002000020803020110020300040000210 0x4008000010000020000000080080000100000040203980200200001063002000002d1 0x80800040002000020803020110020300040000210) rfl (by decide +kernel)
theorem r973978 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) 7 8) :=
  closeBlock _ (.show3 0x80800040002000130803020110020300040000210 0x4008000010000020000000080080000100001c60203980200200001063002000002d1 0x4008000010000020000000080080000100000260200180200200001003002000002d1) rfl (by decide +kernel)
theorem r973979 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97397a : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) 7 10) :=
  closeBlock _ (.show3 0x80800040002000040803020110020300040000210 0x4008000010000020000000080080000100000080203980200200001063002000002d1 0x4008000010000020000000080080000100000280200180200200001003002000002d1) rfl (by decide +kernel)
theorem r97397b : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97397c : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97397d : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97397e : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) 7 14) :=
  closeBlock _ (.fork 473486 (.fork 473470 (.show3 0x80800040002000080103020110020300040000210 0x4008000010000020000000080080000100000100043980200200001063002000002d1 0x80800040002000080103020110020300040000210) (.show3 0x80800040002000080203020110020300040000210 0x4008000010000020000000080080000100000100083980200200001063002000002d1 0x80800040002000080203020110020300040000210)) (.fork 473518 (.show3 0x80800040002000081303020110020300040000210 0x40080000100000200000000800800001000001038c3980200200001063002000002d1 0x40080000100000200000000800800001000003000c0180200200001003002000002d1) (.show3 0x80800040002000080403020110020300040000210 0x4008000010000020000000080080000100000100103980200200001063002000002d1 0x80800040002000080403020110020300040000210))) rfl (by decide +kernel)
theorem r97397f : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97397 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 7) :=
  cases16 _ 7 (by decide) r973970 r973971 r973972 r973973 r973974 r973975 r973976 r973977 r973978 r973979 r97397a r97397b r97397c r97397d r97397e r97397f
theorem r97398 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97399 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9739a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 10) :=
  closeBlock _ (.fork 670178 (.fork 670094 (.fork 670078 (.show3 0x80800040002000080105020110040500040000210 0x80800040002000080105020110040500040000210 0x80800040002000080105020110040500040000210) (.show3 0x80800040002000080205020110040500040000210 0x80800040002000080205020110040500040000210 0x80800040002000080205020110040500040000210)) (.fork 670126 (.show3 0x80800040002000081705020110040500040000210 0x80800040002000081705020110040500040000210 0x40080000100000200000000800800001000003001c0280200200002005002000002d1) (.show3 0x80800040002000080405020110040500040000210 0x80800040002000080405020110040500040000210 0x80800040002000080405020110040500040000210))) (.fork 670184 (.fork 670183 (.show3 0x80800040002000010805020110040500040000210 0x80800040002000010805020110040500040000210 0x80800040002000010805020110040500040000210) (.show3 0x80800040002000020805020110040500040000210 0x80800040002000020805020110040500040000210 0x80800040002000020805020110040500040000210)) (.fork 670186 (.show3 0x80800040002000170805020110040500040000210 0x80800040002000170805020110040500040000210 0x80800040002000170805020110040500040000210) (.show3 0x80800040002000040805020110040500040000210 0x80800040002000040805020110040500040000210 0x80800040002000040805020110040500040000210)))) rfl (by decide +kernel)
theorem r9739b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9739c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 12) :=
  closeBlock _ (.fork 801198 (.show3 0x4008000010000020000000080080000100000020103980200200039873002000002d1 0x4008000010000020000000080080000100000020103980200200031863002000002d1 0x4008000010000020000000080080000100000220100180200200001803002000002d1) (.show3 0x4008000010000020000000080080000100000100103b8020020000b077002000002d1 0x4008000010000020000000080080000100000100103b80200200003077002000002d1 0x80800040002000080407020110060700040000210)) rfl (by decide +kernel)
theorem r9739d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 13) :=
  closeBlock _ (.fork 866791 (.show3 0x8080004000200001e0c1020110c0c100044800210 0x8080004000200001e0c1020110c0c100044800210 0x8080004000200001e0c1020110c0c100044800210) (.fork 866794 (.show3 0x4008000010000020000000080080000100000040203980200200009873002000002d1 0x4008000010000020000000080080000100000040203980200200001863002000002d1 0x80800040002000020803020110030300040000210) (.show3 0x80800040002000040805020110050500040000210 0x80800040002000040805020110050500040000210 0x80800040002000040805020110050500040000210))) rfl (by decide +kernel)
theorem r9739e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9739f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9739 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 9) :=
  cases16 _ 1 (by decide) r97390 r97391 r97392 r97393 r97394 r97395 r97396 r97397 r97398 r97399 r9739a r9739b r9739c r9739d r9739e r9739f
theorem r973a : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973b : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973c0 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973c1 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) 7 1) :=
  closeBlock _ (.show3 0x40080000100000200000000800800001000006c010010020020000a001002000002d1 0x80800040002000560412020110042100040000210 0x40080000100000200000000800800001000002c0100100200200002001002000002d1) rfl (by decide +kernel)
theorem r973c2 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) 7 2) :=
  closeBlock _ (.fork 867490 (.show3 0x8080004000200001e0c1020110c0c100044800210 0x8080004000200001e0c1020110c0c100044800210 0x8080004000200001e0c1020110c0c100044800210) (.show3 0x4008000010000020000000080080000100000020103980200200039873002000002d1 0x4008000010000020000000080080000100000020103980200200039873002000002d1 0x4008000010000020000000080080000100000220103180200200031863002000002d1)) rfl (by decide +kernel)
theorem r973c3 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973c4 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973c5 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973c6 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973c7 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973c8 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973c9 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973ca : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973cb : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973cc : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973cd : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973ce : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973cf : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973c : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 12) :=
  cases16 _ 7 (by decide) r973c0 r973c1 r973c2 r973c3 r973c4 r973c5 r973c6 r973c7 r973c8 r973c9 r973ca r973cb r973cc r973cd r973ce r973cf
theorem r973d0 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973d1 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) 7 1) :=
  closeBlock _ (.show3 0x80800040002000040104020110040500040000210 0x80800040002000040104020110040500040000210 0x80800040002000040104020110040500040000210) rfl (by decide +kernel)
theorem r973d2 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973d3 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973d4 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973d5 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973d6 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) 7 6) :=
  closeBlock _ (.fork 998790 (.show3 0x10085014028400008000159 0x800800000400000200000002a00010002001100c00c00002d00e10020010000d00c110044c802320 0x800800000400000200000002a00010002001100c00c00002d00e10020010000d00c110044c802320) (.show3 0x106110c6038400008000159 0x1000800000100000020000004000000800000100000000010004000000100ac036002000800001002b00800000353 0x800800000400000200000002d1a01000200110000841a00251aa1a02001000008001900440002320)) rfl (by decide +kernel)
theorem r973d7 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973d8 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973d9 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973da : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) 7 10) :=
  closeBlock _ (.fork 802090 (.show3 0x200800000401020098941000204094010202002000002040001020222a8 0x200800000401020098941000204094010202002000002040001020222a8 0x1000800000100000020000004000000800000100000000010004000000a000c046002000800000600300800000353) (.fork 802202 (.show3 0x4008000010000020000000080080000100000080043980200200039873002000002d1 0x4008000010000020000000080080000100000080043980200200031863002000002d1 0x4008000010000020000000080080000100000280043180200200021843002000002d1) (.show3 0x106110c6030400008000159 0x80080000040000020000000401002002001010002001000401002002001000001001000400022320 0x1000800000100000020000004000000800000100000000010004000000a000c046002000800000600300800000353))) rfl (by decide +kernel)
theorem r973db : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973dc : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) 7 12) :=
  closeBlock _ (.fork 212396 (.show3 0x80800040002000120421020110014100040000210 0x80800040002000120421020110014100040000210 0x80800040002000120421020110014100040000210) (.show3 0x80800040002000120421020110014100040000210 0x80800040002000120421020110014100040000210 0x80800040002000120421020110014100040000210)) rfl (by decide +kernel)
theorem r973dd : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973de : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973df : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973d : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 13) :=
  cases16 _ 7 (by decide) r973d0 r973d1 r973d2 r973d3 r973d4 r973d5 r973d6 r973d7 r973d8 r973d9 r973da r973db r973dc r973dd r973de r973df
theorem r973e0 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973e1 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) 7 1) :=
  closeBlock _ (.fork 540401 (.fork 409249 (.fork 147105 (.fork 81569 (.show3 0x80800040002000010408020110010100040000210 0x80800040002000010408020110010100040000210 0x80800040002000010408020110010100040000210) (.show3 0x80800040002000000408020110000100040000210 0x80800040002000000408020110000100040000210 0x80800040002000000408020110000100040000210)) (.fork 212641 (.show3 0x80800040002000010408020110010100040000210 0x80800040002000010408020110010100040000210 0x80800040002000010408020110010100040000210) (.show3 0x80800040002000010408020110010100040000210 0x80800040002000010408020110010100040000210 0x80800040002000010408020110010100040000210))) (.fork 540273 (.fork 474785 (.show3 0x80800040002000030408020110020300040000210 0x4008000010000020000000080080000100000860100c00200200001063002000002d1 0x4008000010000020000000080080000100000e60100400200200001073002000002d1) (.show3 0x80800040002000030408020110020300040000210 0x4008000010000020000000080080000100000860100c00200200001063002000002d1 0x4008000010000020000000080080000100000e60100400200200001073002000002d1)) (.fork 540321 (.show3 0x4008000010000020000000080080000100000e60080400200200009073002000002d1 0x4008000010000020000000080080000100000860080c00200200001063002000002d1 0x4008000010000020000000080080000100000e60080400200200001073002000002d1) (.show3 0x4008000010000020000000080080000100000f8010040020020000a07d002000002d1 0x4008000010000020000000080080000100000f80100c0020020000207d002000002d1 0x4008000010000020000000080080000100000f8010040020020000207d002000002d1)))) (.fork 736929 (.fork 671361 (.fork 671265 (.show3 0x4008000010000020000000080080000100000f0020040020020000c079002000002d1 0x4008000010000020000000080080000100000900200c00200200004069002000002d1 0x4008000010000020000000080080000100000f00200400200200004079002000002d1) (.show3 0x808000400020000c0108020110040d00040000210 0x808000400020000c0108020110040d00040000210 0x808000400020000c0108020110040d00040000210)) (.fork 671393 (.show3 0x4008000010000020000000080080000100000f8000040020020000a07d002000002d1 0x4008000010000020000000080080000100000f80000c0020020000207d002000002d1 0x4008000010000020000000080080000100000f8000040020020000207d002000002d1) (.show3 0x808000400020000c0408020110040d00040000210 0x808000400020000c0408020110040d00040000210 0x808000400020000c0408020110040d00040000210))) (.fork 867969 (.fork 802465 (.show3 0x808000400020000c0408020110040d00040000210 0x808000400020000c0408020110040d00040000210 0x808000400020000c0408020110040d00040000210) (.show3 0x10000970085c08000100408170b8082e002104000080002269 0x80080000040000020000001000400802001010000000000000400802001000002001000400022320 0x80080000040000020000001000400802001010000000000000400802001000002001000400022320)) (.fork 868001 (.show3 0x80800040002000e01008020110e0e100040800210 0x80800040002000e01008020110e0e100040800210 0x80800040002000e01008020110e0e100040800210) (.show3 0x80800040002000080408020110080900040000210 0x80800040002000080408020110080900040000210 0x80800040002000080408020110080900040000210))))) rfl (by decide +kernel)
theorem r973e2 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973e3 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973e4 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973e5 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973e6 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973e7 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973e8 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973e9 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973ea : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973eb : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973ec : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973ed : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973ee : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973ef : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973e : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 14) :=
  cases16 _ 7 (by decide) r973e0 r973e1 r973e2 r973e3 r973e4 r973e5 r973e6 r973e7 r973e8 r973e9 r973ea r973eb r973ec r973ed r973ee r973ef
theorem r973f0 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973f1 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) 7 1) :=
  closeBlock _ (.fork 868225 (.show3 0x80800040002000f0e008020110f0f100044800210 0x80800040002000f0e008020110f0f100044800210 0x80800040002000f0e008020110f0f100044800210) (.show3 0x80800040002000e01008020110e0e100040800210 0x80800040002000e01008020110e0e100040800210 0x80800040002000e01008020110e0e100040800210)) rfl (by decide +kernel)
theorem r973f2 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973f3 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973f4 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973f5 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) 7 5) :=
  closeBlock _ (.fork 933829 (.show3 0x80800040002000f0e008020110f0f100044800210 0x80800040002000f0e008020110f0f100044800210 0x80800040002000f0e008020110f0f100044800210) (.show3 0x80800040002000280008020110082900040000210 0x80800040002000280008020110082900040000210 0x80800040002000280008020110082900040000210)) rfl (by decide +kernel)
theorem r973f6 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973f7 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973f8 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) 7 8) :=
  closeBlock _ (.show3 0x80800040002000f0e008020110e0f100044800210 0x80800040002000f0e008020110e0f100044800210 0x80800040002000f0e008020110e0f100044800210) rfl (by decide +kernel)
theorem r973f9 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973fa : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973fb : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973fc : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) 7 12) :=
  closeBlock _ (.show3 0x8080004000200080f008020110f08100044800210 0x8080004000200080f008020110f08100044800210 0x8080004000200080f008020110f08100044800210) rfl (by decide +kernel)
theorem r973fd : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) 7 13) :=
  closeBlock _ (.show3 0x80800040002000e0f008020110f0e100044800210 0x80800040002000e0f008020110f0e100044800210 0x80800040002000e0f008020110f0e100044800210) rfl (by decide +kernel)
theorem r973fe : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) 7 14) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000101e0040020020003c009002000002d1 0x4008000010000020000000080080000100000101200c00200200024029002000002d1 0x4008000010000020000000080080000100000301e0040020020003c019002000002d1) rfl (by decide +kernel)
theorem r973ff : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r973f : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) 5 15) :=
  cases16 _ 7 (by decide) r973f0 r973f1 r973f2 r973f3 r973f4 r973f5 r973f6 r973f7 r973f8 r973f9 r973fa r973fb r973fc r973fd r973fe r973ff
theorem r973 : dead (revise (revise (revise (seed 4) 0 9) 4 7) 3 3) :=
  cases16 _ 5 (by decide) r9730 r9731 r9732 r9733 r9734 r9735 r9736 r9737 r9738 r9739 r973a r973b r973c r973d r973e r973f
theorem r974 : dead (revise (revise (revise (seed 4) 0 9) 4 7) 3 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r975 : dead (revise (revise (revise (seed 4) 0 9) 4 7) 3 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r976 : dead (revise (revise (revise (seed 4) 0 9) 4 7) 3 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r977 : dead (revise (revise (revise (seed 4) 0 9) 4 7) 3 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9780 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9781 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9782 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9783 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) 5 3) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000041e8008020300000c018002000002d1 0x4008000010000020000000080080000100000041a80880205000004028002000002d1 0x4008000010000020000000080080000100000241e80080201000004008002000002d1) rfl (by decide +kernel)
theorem r9784 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9785 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9786 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9787 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9788 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9789 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r978a : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r978b : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r978c : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r978d : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) 5 13) :=
  closeBlock _ (.show3 0x4000800000010000000200000000000800080000001000000000400040000002040200000008201000400040880020000000000880201020000023e1 0x4000800000010000000200000000000800080000001000000000400040000002040200000008201000400040880020000000000080201020000023e1 0x80080000040000020000000200110000220110000120100200111002010000001030100400002320) rfl (by decide +kernel)
theorem r978e : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) 5 14) :=
  closeBlock _ (.show3 0x80800040002000e0010802111020f100044800210 0x80800040002000e0010802111020f100044800210 0x80800040002000e0010802111020f100044800210) rfl (by decide +kernel)
theorem r978f : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) 5 15) :=
  closeBlock _ (.fork 954165 (.show3 0x80800040002000e00108021110e0f100044800210 0x80800040002000e00108021110e0f100044800210 0x80800040002000e00108021110e0f100044800210) (.show3 0x80800040002000280108021110083900040000210 0x80800040002000280108021110083900040000210 0x80800040002000280108021110083900040000210)) rfl (by decide +kernel)
theorem r978 : dead (revise (revise (revise (seed 4) 0 9) 4 7) 3 8) :=
  cases16 _ 5 (by decide) r9780 r9781 r9782 r9783 r9784 r9785 r9786 r9787 r9788 r9789 r978a r978b r978c r978d r978e r978f
theorem r9790 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9791 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9792 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9793 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9794 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9795 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9796 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9797 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9798 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9799 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r979a : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r979b : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r979c : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) 5 12) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000020203d8020e600009073002000002d1 0x4008000010000020000000080080000100000020203d8020c600001063002000002d1 0x4008000010000020000000080080000100000220203d8020e600001073002000002d1) rfl (by decide +kernel)
theorem r979d : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) 5 13) :=
  closeBlock _ (.fork 1023272 (.show3 0x80800040002000d101a1024110014100040000210 0x80800040002000d101a1024110014100040000210 0x80800040002000d101a1024110014100040000210) (.show3 0x4008000010000020000000080080000100000020040c0020420000c021002000002d1 0x4008000010000020000000080080000100000020040c00204200004021002000002d1 0x80800040002000110128025110085100040000210)) rfl (by decide +kernel)
theorem r979e : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r979f : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r979 : dead (revise (revise (revise (seed 4) 0 9) 4 7) 3 9) :=
  cases16 _ 5 (by decide) r9790 r9791 r9792 r9793 r9794 r9795 r9796 r9797 r9798 r9799 r979a r979b r979c r979d r979e r979f
theorem r97a : dead (revise (revise (revise (seed 4) 0 9) 4 7) 3 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97b : dead (revise (revise (revise (seed 4) 0 9) 4 7) 3 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97c0 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97c1 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) 7 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97c2 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97c3 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97c4 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97c5 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97c6 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97c7 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97c8 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97c9 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ca : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97cb : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97cc : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97cd : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) 7 13) :=
  closeBlock _ (.show3 0x80800040002000010104020410010400040000210 0x80800040002000010104020410010400040000210 0x80800040002000010104020410010400040000210) rfl (by decide +kernel)
theorem r97ce : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97cf : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97c : dead (revise (revise (revise (seed 4) 0 9) 4 7) 3 12) :=
  cases16 _ 7 (by decide) r97c0 r97c1 r97c2 r97c3 r97c4 r97c5 r97c6 r97c7 r97c8 r97c9 r97ca r97cb r97cc r97cd r97ce r97cf
theorem r97d0 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d1 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d2 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d30 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d31 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d32 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d33 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d34 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d35 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d36 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d37 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d38 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d39 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d3a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d3b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d3c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d3d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) 1 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d3e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d3f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) 1 15) :=
  closeBlock _ (.show3 0x208008828a221020400012800198 0x4008000010000020000000080080000100000020040880201000004028002000002d1 0x4008000010000020000000080080000100000221440080205000004028002000002d1) rfl (by decide +kernel)
theorem r97d3 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 3) :=
  cases16 _ 1 (by decide) r97d30 r97d31 r97d32 r97d33 r97d34 r97d35 r97d36 r97d37 r97d38 r97d39 r97d3a r97d3b r97d3c r97d3d r97d3e r97d3f
theorem r97d4 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d5 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d6 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d7 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d8 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97d9 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97da : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97db : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97dc : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97dd : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97de : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97df0 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) 6 0) :=
  closeBlock _ (.fork 121359 (.show3 0x80800040002000088010020810c82800044800210 0x80800040002000088010020810c82800044800210 0x80800040002000088010020810c82800044800210) (.fork 577807 (.show3 0x808000400020000802040208100c0c00040000210 0x808000400020000802040208100c0c00040000210 0x808000400020000802040208100c0c00040000210) (.show3 0x808000400020000880a8020810904800044800210 0x808000400020000880a8020810904800044800210 0x808000400020000880a8020810904800044800210))) rfl (by decide +kernel)
theorem r97df1 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) 6 1) :=
  closeBlock _ (.fork 448543 (.fork 317983 (.show3 0x80800040002000080c04020c100c0c00040000210 0x80800040002000080c04020c100c0c00040000210 0x80800040002000080c04020c100c0c00040000210) (.fork 383519 (.show3 0x80800040002000080c04020c100e0c00040000210 0x80800040002000080c04020c100e0c00040000210 0x80800040002000080c04020c100e0c00040000210) (.show3 0x80800040002000084c04028c102c8c00040800210 0x80800040002000084c04028c102c8c00040800210 0x80800040002000084c04028c102c8c00040800210))) (.fork 580639 (.fork 449055 (.show3 0x4008000010000020000000080080000100000101a00000209000009048002000002d1 0x8080004000200008c81002881002a800044800210 0x4008000010000020000000080080000100000301e0000020f000001078002000002d1) (.show3 0x80800040002000080c04020c10020c00040000210 0x80800040002000080c04020c10020c00040000210 0x80800040002000080c04020c10020c00040000210)) (.fork 842271 (.show3 0x800800000400000200000008200200002008100e88c88080c88e88020c88000100c880040c802320 0x100080000010000002000000400000080000010000000001000400000040020030002004000001002800800000353 0x100008000000010000000020000000000002000080000000100000000200000000400000000040000000000002010400003ff11df8800c077e23ff100020cfc40000000019f880800c802462) (.show3 0x80800040002000080c04020c100e0c00040000210 0x80800040002000080c04020c100e0c00040000210 0x80800040002000080c04020c100e0c00040000210)))) rfl (by decide +kernel)
theorem r97df2 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97df3 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) 6 3) :=
  closeBlock _ (.show3 0x800800000400000200000008001200002008100f99f99080010f99020f99000100f990044c802320 0x1000804202100400008040244420044000008400008400226b 0x100008000000010000000020000000000002000080000000100000000200000000400000000040000400000002010400003ff33ff9900c000043ff320020ffcc800000001ff990804c802462) rfl (by decide +kernel)
theorem r97df4 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97df5 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97df6 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97df7 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97df8 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97df9 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) 6 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97dfa : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97dfb : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97dfc : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97dfd : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97dfe : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97dff : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97df : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) 7 15) :=
  cases16 _ 6 (by decide) r97df0 r97df1 r97df2 r97df3 r97df4 r97df5 r97df6 r97df7 r97df8 r97df9 r97dfa r97dfb r97dfc r97dfd r97dfe r97dff
theorem r97d : dead (revise (revise (revise (seed 4) 0 9) 4 7) 3 13) :=
  cases16 _ 7 (by decide) r97d0 r97d1 r97d2 r97d3 r97d4 r97d5 r97d6 r97d7 r97d8 r97d9 r97da r97db r97dc r97dd r97de r97df
theorem r97e00 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e01 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) 5 1) :=
  closeBlock _ (.fork 516359 (.fork 385287 (.fork 254215 (.fork 123143 (.show3 0x80800040002000020002020810000800040000210 0x80800040002000020002020810000800040000210 0x80800040002000020002020810000800040000210) (.fork 188679 (.show3 0x400800001000002000000008008000010000004200350020100003d04a002000002d1 0x4008000010000020000000080080000100000042002d0020100002502a002000002d1 0x4008000010000020000000080080000100000242003d0020100003d07a002000002d1) (.show3 0x80800040002000020903020810010900040000210 0x80800040002000020903020810010900040000210 0x80800040002000020903020810010900040000210))) (.fork 319751 (.show3 0x80800040002000020903020810010900040000210 0x80800040002000020903020810010900040000210 0x80800040002000020903020810010900040000210) (.fork 385286 (.show3 0x80800040002000020002020810000800040000210 0x80800040002000020002020810000800040000210 0x80800040002000020002020810000800040000210) (.show3 0x2080084106191008400016800198 0x4008000010000020000000080080000100000040002d0020100000102a002000002d1 0x4008000010000020000000080080000100000242003d0020100000907a002000002d1)))) (.fork 385294 (.fork 385289 (.show3 0x2080084106191008400016800198 0x4008000010000020000000080080000100000040002d0020100000102a002000002d1 0x4008000010000020000000080080000100000242003d0020100000907a002000002d1) (.fork 385290 (.show3 0x808000400020008880c8020810a88800044800210 0x808000400020008880c8020810a88800044800210 0x808000400020008880c8020810a88800044800210) (.show3 0x20800dc1077dd008400016800198 0x4008000010000020000000080080000100000082083a0020100000207c002000002d1 0x4008000010000020000000080080000100000282083a0020100000a07c002000002d1))) (.fork 450823 (.fork 385295 (.show3 0x80800040002000088048020810288800044800210 0x80800040002000088048020810288800044800210 0x80800040002000088048020810288800044800210) (.show3 0x80800040002000088048020810288800044800210 0x80800040002000088048020810288800044800210 0x80800040002000088048020810288800044800210)) (.fork 450826 (.show3 0x400800001000002000000008008000010000004200150020100000904a002000002d1 0x4008000010000020000000080080000100000040002d0020100000102a002000002d1 0x4008000010000020000000080080000100000242003d0020100000107a002000002d1) (.show3 0x400800001000002000000008008000010000008208360020100000906c002000002d1 0x4008000010000020000000080080000100000082083e0020100000107c002000002d1 0x4008000010000020000000080080000100000282083e0020100000107c002000002d1))))) (.fork 647431 (.fork 581897 (.fork 581894 (.show3 0x400800001000002000000008008000010000004200150020100000904a002000002d1 0x4008000010000020000000080080000100000040002d0020100000102a002000002d1 0x4008000010000020000000080080000100000242003d0020100000107a002000002d1) (.fork 581895 (.show3 0x808000400020000280a2020810904800044800210 0x808000400020000280a2020810904800044800210 0x808000400020000280a2020810904800044800210) (.show3 0x808000400020000280a2020810904800044800210 0x808000400020000280a2020810904800044800210 0x808000400020000280a2020810904800044800210))) (.fork 581902 (.fork 581898 (.show3 0x80800040002000c880e802081090c800044800210 0x80800040002000c880e802081090c800044800210 0x80800040002000c880e802081090c800044800210) (.show3 0x800800000400000200000004000200002008100920e0c004920e0c0200080001004080040c802320 0x1000200603158a8000804aa00420142a0000840000e480226b 0x10a8425a808400008000159)) (.fork 581903 (.show3 0x808000400020000880a8020810904800044800210 0x808000400020000880a8020810904800044800210 0x808000400020000880a8020810904800044800210) (.show3 0x808000400020000880a8020810904800044800210 0x808000400020000880a8020810904800044800210 0x808000400020000880a8020810904800044800210)))) (.fork 844039 (.fork 712967 (.show3 0x400800001000002000000008008000010000004200110020100002c048002000002d1 0x80800040002000020002020810080800040000210 0x80800040002000020002020810080800040000210) (.fork 778503 (.show3 0x400800001000002000000008008000010000004208110020100000a048002000002d1 0x80800040002000020202020810040800040000210 0x80800040002000020202020810040800040000210) (.show3 0x2080084106191000400016800198 0x80800040002000020202020810040800040000210 0x80800040002000020202020810040800040000210))) (.fork 975111 (.fork 909575 (.show3 0x808000400020000200a2020810104800040000210 0x808000400020000200a2020810104800040000210 0x808000400020000200a2020810104800040000210) (.show3 0x10084212030400008000159 0x80800040002000020002020810080800040000210 0x80800040002000020002020810080800040000210)) (.fork 1040647 (.show3 0x400800001000002000000008008000010000004200110020100000c048002000002d1 0x80800040002000020002020810080800040000210 0x80800040002000020002020810080800040000210) (.show3 0x2080084106191000400016800198 0x80800040002000020002020810080800040000210 0x80800040002000020002020810080800040000210)))))) rfl (by decide +kernel)
theorem r97e02 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e03 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) 5 3) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000004200008020100003d07a002000002d1 0x400800001000002000000008008000010000004200088020100002506a002000002d1 0x400800001000002000000008008000010000024200008020100003d07a002000002d1) rfl (by decide +kernel)
theorem r97e04 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e05 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e06 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e07 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e08 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e09 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e0a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e0b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e0c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e0d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e0e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e0f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e0 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 0) :=
  cases16 _ 5 (by decide) r97e00 r97e01 r97e02 r97e03 r97e04 r97e05 r97e06 r97e07 r97e08 r97e09 r97e0a r97e0b r97e0c r97e0d r97e0e r97e0f
theorem r97e10 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e11 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) 5 1) :=
  closeBlock _ (.fork 581918 (.fork 581914 (.show3 0x800800000400000200000c08200200002008100c08c08408c08c080200080001004080040c802320 0x10000800000001000000002000000004000000008000000010000000000001000040000000104000000000000200040000000100208000400020021000200004000000000000808000002463 0x10a0425a808400008000159) (.show3 0x80080000040000020000000420020000200810082c80c00480c80c0200080001004080040c802320 0x1000200603158a8000804aa04020142a0000840000e080226b 0x10a8425a808400008000159)) (.fork 581919 (.show3 0x8008000004000002000000082002000020081008080080088088080200080001004080040c802320 0x100080000010000002000000400000080000010000000001000400000040020030002004000001002800800000353 0x10a8425a808400008000159) (.show3 0x800800000400000200000008200200002008100a00808080c80c800200080001004080040c802320 0x100080000010000002000000400000080000010000000001000400000040020030002004000001002800800000353 0x10a8425a808400008000159))) rfl (by decide +kernel)
theorem r97e12 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) 5 2) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000041a8008020100003d07a002000002d1 0x400800001000002000000008008000010000004128088020100002506a002000002d1 0x80800040002000020a010208100a0a00040000210) rfl (by decide +kernel)
theorem r97e13 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) 5 3) :=
  closeBlock _ (.fork 385818 (.show3 0x2080090192491008400016800198 0x400800001000002000000008008000010000004128088020100002506a002000002d1 0x80800040002000020a010208100a0a00040000210) (.fork 385821 (.show3 0x80800040002000044501020810242c00040000210 0x80800040002000044501020810242c00040000210 0x80800040002000044501020810242c00040000210) (.show3 0x8080004000200080c001020810a0a800044800210 0x8080004000200080c001020810a0a800044800210 0x8080004000200080c001020810a0a800044800210))) rfl (by decide +kernel)
theorem r97e14 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e15 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e16 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) 5 6) :=
  closeBlock _ (.show3 0x80800040002000c0e002020810100800044800210 0x80800040002000c0e002020810100800044800210 0x80800040002000c0e002020810100800044800210) rfl (by decide +kernel)
theorem r97e17 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e18 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e19 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e1a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e1b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e1c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) 5 12) :=
  closeBlock _ (.show3 0x800800000400000200000001008029002008100002a2900142952902000800002002900408002320 0x10008000001000000200000040000008000001000000000100040000000802c076002004000000402b00800000353 0x10c8508a810400008000159) rfl (by decide +kernel)
theorem r97e1d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) 5 13) :=
  closeBlock _ (.fork 519447 (.fork 322839 (.fork 191767 (.fork 126231 (.show3 0x4000800000010000000200000000000800080000001000000000408a00040002001000000140028004000a02140020001000000940028020000023e1 0x200800002041020081941000044080010202001000000440001020222a8 0x10c8509a802400008000159) (.show3 0x4008000010000020000000080080000100000041a8250020100003d00a002000002d1 0x4008000010000020000000080080000100000041280d0020100002502a002000002d1 0x80800040002000020a0a0208100a0a00040000210)) (.fork 257303 (.show3 0x80800040002000020b0b020810010b00040000210 0x40080000100000200000000800800001000000412c0d8020100000082b002000002d1 0x80800040002000020b0b020810010b00040000210) (.show3 0x80800040002000020b0b020810010b00040000210 0x40080000100000200000000800800001000000412c0d8020100000082b002000002d1 0x80800040002000020b0b020810010b00040000210))) (.fork 388383 (.fork 388375 (.show3 0x20800a8122ad5008400016800198 0x4008000010000020000000080080000100000041280d0020100002502a002000002d1 0x80800040002000020a0a0208100a0a00040000210) (.show3 0x80800040002000024a8a020810220a00040000210 0x4008000010000020000000080080000100000041280d0020100000102a002000002d1 0x80800040002000024a8a020810220a00040000210)) (.fork 453911 (.show3 0x80800040002000084888020810280800040000210 0x80800040002000084888020810280800040000210 0x80800040002000084888020810280800040000210) (.fork 519442 (.show3 0x80800040002000020a0a020810020a00040000210 0x4008000010000020000000080080000100000041280d0020100000102a002000002d1 0x80800040002000020a0a020810020a00040000210) (.show3 0x80800040002000010903020810020a00040000210 0x400800001000002000000008008000010000002124098020100000102a002000002d1 0x400800001000002000000008008000010000022164198020100000106a002000002d1))))) (.fork 781591 (.fork 584983 (.fork 584979 (.show3 0x80800040002000020a0a020810020a00040000210 0x4008000010000020000000080080000100000041280d0020100000102a002000002d1 0x80800040002000020a0a020810020a00040000210) (.show3 0x808000400020000161d002081090a800044800210 0x808000400020000161d002081090a800044800210 0x808000400020000161d002081090a800044800210)) (.fork 650519 (.show3 0x1000800000100000020000004000000800000100000000010004000000100a8014002004000007400a00800000353 0x4008000010000020000000080080000100000041280d0020100002502a002000002d1 0x1000800000100000020000000002000800000100000020000004000000977eb3f40020040003ff51fa00804800352) (.fork 716055 (.show3 0x4008000010000020000000080080000100000040a8250020100000d00a002000002d1 0x4008000010000020000000080080000100000041280d0020100001502a002000002d1 0x80800040002000020a0a0208100a0a00040000210) (.show3 0x4008000010000020000000080080000100000041a8250020100000a00a002000002d1 0x4008000010000020000000080080000100000041e83d0020100000206a002000002d1 0x80800040002000020a0a020810040a00040000210)))) (.fork 912663 (.fork 847127 (.show3 0x4008000010000020000000080080000100000041a8250020100000a00a002000002d1 0x4008000010000020000000080080000100000041e83d0020100000206a002000002d1 0x80800040002000020a0a020810040a00040000210) (.show3 0x4000800000010000000200000000000800080000001000000000408a00040002001000000000028004000a02140020001000000940028020000023e1 0x100080000010000002000000400000080000010000000001000400000010028034002004000001402a00800000353 0x10c0508a810400008000159)) (.fork 978199 (.show3 0x4008000010000020000000080080000100000040a8250020100002d00a002000002d1 0x4008000010000020000000080080000100000041280d0020100000502a002000002d1 0x80800040002000020a0a0208100a0a00040000210) (.fork 1043735 (.show3 0x4008000010000020000000080080000100000040a8250020100000c00a002000002d1 0x4008000010000020000000080080000100000041280d0020100000402a002000002d1 0x80800040002000020a0a020810080a00040000210) (.show3 0x4008000010000020000000080080000100000040a8250020100000c00a002000002d1 0x4008000010000020000000080080000100000041280d0020100000402a002000002d1 0x80800040002000020a0a020810080a00040000210)))))) rfl (by decide +kernel)
theorem r97e1e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e1f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) 5 15) :=
  closeBlock _ (.fork 585501 (.fork 585499 (.show3 0x80800040002000040c08020810020c00040000210 0x80800040002000040c08020810020c00040000210 0x80800040002000040c08020810020c00040000210) (.fork 585500 (.show3 0x4008000010000020000000080080000100000081b0040020100003e00c002000002d1 0x4008000010000020000000080080000100000081f00c0020100003e02c002000002d1 0x4008000010000020000000080080000100000281f0040020100003e01c002000002d1) (.show3 0x8080004000200080e008020810f08800044800210 0x8080004000200080e008020810f08800044800210 0x8080004000200080e008020810f08800044800210))) (.fork 585503 (.show3 0x80800040002000c0e008020810f0c800044800210 0x80800040002000c0e008020810f0c800044800210 0x80800040002000c0e008020810f0c800044800210) (.fork 913176 (.show3 0x4008000010000020000000080080000100000101a0040020100003c008002000002d1 0x4008000010000020000000080080000100000101200c00201000024028002000002d1 0x4008000010000020000000080080000100000301e0040020100003c018002000002d1) (.show3 0x80800040002000f0f008020810e0f800044800210 0x80800040002000f0f008020810e0f800044800210 0x80800040002000f0f008020810e0f800044800210)))) rfl (by decide +kernel)
theorem r97e1 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 1) :=
  cases16 _ 5 (by decide) r97e10 r97e11 r97e12 r97e13 r97e14 r97e15 r97e16 r97e17 r97e18 r97e19 r97e1a r97e1b r97e1c r97e1d r97e1e r97e1f
theorem r97e2 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e30 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) 5 0) :=
  closeBlock _ (.fork 712763 (.fork 319543 (.fork 188471 (.show3 0x40008000000100000002000000000008000800000010000000000000400400020010000000080010000004000c0020001000000808008020000023e1 0x2008000000a01004014010090004080010060090000804400014a0022a8 0x808000400020002001e902081001e900044800210) (.show3 0x80080000040000020000000200102800200810000122902001013802000800000102800400002320 0x2008000000601004018010090004800010060090000804400014a0022a8 0x10a9425a80a400008000159)) (.fork 712757 (.show3 0x20800df7077dd008400016800198 0x80080000040000020000000200101000200810001001002001001002000800001001800400002320 0x100080000010000002000000000200080000010000002000000400000090007ff60020040000003dfb00804800352) (.fork 712759 (.show3 0x400800001000002000000008008000010000000004018020100000a01c002000002d1 0x80800040002000200103020810040c00040000210 0x80800040002000200103020810040c00040000210) (.show3 0x400800001000002000000008008000010000004004018020100000a01c002000002d1 0x80800040002000020103020810040c00040000210 0x80800040002000020103020810040c00040000210)))) (.fork 974901 (.fork 778295 (.show3 0x400800001000002000000008008000010000008004018020100000a01c002000002d1 0x80800040002000040103020810040c00040000210 0x400800001000002000000008008000010000028004018020100000200c002000002d1) (.fork 909367 (.show3 0x2080084106191000400016800198 0x80800040002000020103020810040c00040000210 0x80800040002000020103020810040c00040000210) (.show3 0x400800001000002000000008008000010000004004008020100000c018002000002d1 0x80800040002000020101020810080800040000210 0x80800040002000020101020810080800040000210))) (.fork 974903 (.show3 0x80800040002000200101020810080800040000210 0x80800040002000200101020810080800040000210 0x80800040002000200101020810080800040000210) (.fork 1040439 (.show3 0x400800001000002000000008008000010000004004008020100000c018002000002d1 0x80800040002000020101020810080800040000210 0x80800040002000020101020810080800040000210) (.show3 0x2080084106191000400016800198 0x80800040002000020101020810080800040000210 0x80800040002000020101020810080800040000210))))) rfl (by decide +kernel)
theorem r97e31 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) 5 1) :=
  closeBlock _ (.fork 581943 (.fork 385340 (.fork 254263 (.fork 123191 (.show3 0x4000800000010000000200000000000800080000001000000000400049140002001000000140028004000420140020001000004882428020000023e1 0x4000800000010000000200000000000800080000001000000000400049140002001000001140228004000422940020001000004082428020000023e1 0x1088421a002400008000159) (.fork 188727 (.show3 0x400800001000002000000008008000010000004004350020100003d04a002000002d1 0x4008000010000020000000080080000100000040042d0020100002502a002000002d1 0x8080004000200002010a0208100a0a00040000210) (.show3 0x80800040002000020103020810010900040000210 0x80800040002000020103020810010900040000210 0x80800040002000020103020810010900040000210))) (.fork 319799 (.show3 0x80800040002000020103020810010900040000210 0x80800040002000020103020810010900040000210 0x80800040002000020103020810010900040000210) (.fork 385335 (.show3 0x80800040002000020103020810010900040000210 0x80800040002000020103020810010900040000210 0x80800040002000020103020810010900040000210) (.show3 0x20800df7077dd008400016800198 0x4008000010000020000000080080000100000040042d0020100000102a002000002d1 0x4008000010000020000000080080000100000240043d0020100000907a002000002d1)))) (.fork 450874 (.fork 385343 (.show3 0x20800237077dd008400016800198 0x40008000000100000002000000000008000800000010000001020000430400020010000030406080c1000403840020001000003040608020000023e1 0x40008000000100000002000000000008000800000010000001020000438400020010000038407080e1000403840020001000003840708020000023e1) (.fork 450871 (.show3 0x20800df7077dd008400016800198 0x4008000010000020000000080080000100000100042c00201000004028002000002d1 0x4008000010000020000000080080000100000300043c0020100000c078002000002d1) (.show3 0x8080004000200002010a020810020a00040000210 0x4008000010000020000000080080000100000040042d0020100000102a002000002d1 0x8080004000200002010a020810020a00040000210))) (.fork 516407 (.fork 516402 (.show3 0x8080004000200004010c020810020c00040000210 0x8080004000200004010c020810020c00040000210 0x8080004000200004010c020810020c00040000210) (.show3 0x8080004000200001010b020810020b00040000210 0x4008000010000020000000080080000100000020042d8020100000102b002000002d1 0x4008000010000020000000080080000100000220043d8020100000107b002000002d1)) (.fork 581942 (.show3 0x8080004000200002010a020810020a00040000210 0x4008000010000020000000080080000100000040042d0020100000102a002000002d1 0x8080004000200002010a020810020a00040000210) (.show3 0x808000400020000201a2020810904800040000210 0x808000400020000201a2020810904800040000210 0x808000400020000201a2020810904800040000210))))) (.fork 647479 (.fork 581948 (.fork 581945 (.show3 0x808000400020000201a2020810904800040000210 0x808000400020000201a2020810904800040000210 0x808000400020000201a2020810904800040000210) (.fork 581946 (.show3 0x800800000400000200000c18001200002008100c18c18408010c180200080001004080044c802320 0x100020420311888000804204442004a20000840000a480226b 0x10a0425a808400008000159) (.show3 0x800800000400000200000004001200002008100f3cf3c004010f3c0200080001004080044c802320 0x1000204203158a8000804aa4442014aa0000840000a480226b 0x10a8425a808400008000159))) (.fork 581950 (.fork 581949 (.show3 0x800800000400000200000c18001200002008100c18c18c18010c180200080001004080044c802320 0x100040420315888000804044442004aa8000840000a480226b 0x10c0425a808400008000159) (.show3 0x80800040002000f001f002081090e800044800210 0x80800040002000f001f002081090e800044800210 0x80800040002000f001f002081090e800044800210)) (.fork 581951 (.show3 0x8008000004000002000000080012000020081008188180080108180200080001004080044c802320 0x1008a84203158a8000804aa4442014aa0000840000a480226b 0x10a8425a808400008000159) (.show3 0x800800000400000200000008001200002008100801a08080010d800200080001004080044c802320 0x800800000400000200000008001200002008100801a08080010d800200080001004080044c802320 0x10a8425a808400008000159)))) (.fork 844087 (.fork 713015 (.show3 0x400800001000002000000008008000010000004004110020100002c048002000002d1 0x80800040002000020102020810080800040000210 0x80800040002000020102020810080800040000210) (.fork 778551 (.show3 0x400800001000002000000008008000010000004004110020100000a048002000002d1 0x80800040002000020102020810040800040000210 0x80800040002000020102020810040800040000210) (.show3 0x2080084106191000400016800198 0x80800040002000020102020810040800040000210 0x80800040002000020102020810040800040000210))) (.fork 975159 (.fork 909623 (.show3 0x400800001000002000000008008000010000004004110020100002c048002000002d1 0x808000400020000201a2020810584800040000210 0x808000400020000201a2020810584800040000210) (.show3 0x400800001000002000000008008000010000004004110020100000c048002000002d1 0x80800040002000020102020810080800040000210 0x80800040002000020102020810080800040000210)) (.fork 1040695 (.show3 0x400800001000002000000008008000010000004004110020100000c048002000002d1 0x80800040002000020102020810080800040000210 0x80800040002000020102020810080800040000210) (.show3 0x2080084106191000400016800198 0x80800040002000020102020810080800040000210 0x80800040002000020102020810080800040000210)))))) rfl (by decide +kernel)
theorem r97e32 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e33 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) 5 3) :=
  closeBlock _ (.fork 123703 (.show3 0x80800040002000200101020810e0e800044800210 0x80800040002000200101020810e0e800044800210 0x80800040002000200101020810e0e800044800210) (.show3 0x400800001000002000000008008000010000004004008020100003d07a002000002d1 0x400800001000002000000008008000010000004004088020100002506a002000002d1 0x808000400020000201010208100a0a00040000210)) rfl (by decide +kernel)
theorem r97e34 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e35 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e36 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e37 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e38 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e39 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e3a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e3b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e3c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e3d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) 5 13) :=
  closeBlock _ (.fork 585015 (.fork 388410 (.show3 0x4008000010000020000000080080000100000040043d0020100003d06a002000002d1 0x4008000010000020000000080080000100000040042d0020100002502a002000002d1 0x8080004000200002010a0208100a0a00040000210) (.show3 0x80800040002000040124020810246c00040000210 0x80800040002000040124020810246c00040000210 0x80800040002000040124020810246c00040000210)) (.fork 650551 (.show3 0x10021004028400008000159 0x20800808220a1010400012800198 0x100080000010000002000000000200080000010000002000000400000090007ff60020040003ff7ffb00804800352) (.show3 0x4008000010000020000000080080000100000040043d0020100003d06a002000002d1 0x20800808220a1010400012800198 0x8080004000200002010a0208100a0a00040000210))) rfl (by decide +kernel)
theorem r97e3e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e3f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e3 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 3) :=
  cases16 _ 5 (by decide) r97e30 r97e31 r97e32 r97e33 r97e34 r97e35 r97e36 r97e37 r97e38 r97e39 r97e3a r97e3b r97e3c r97e3d r97e3e r97e3f
theorem r97e4 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e5 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e6 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e7 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e8 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e9 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ea : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97eb : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ec : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 12) :=
  closeBlock _ (.show3 0x20800fc807ffd008400012800198 0x4008000010000020000000080080000100000020a42880201000000829002000002d1 0x4008000010000020000000080080000100000223e43880201000008879002000002d1) rfl (by decide +kernel)
theorem r97ed0 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed1 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 1) :=
  closeBlock _ (.fork 584401 (.fork 322257 (.fork 191185 (.fork 125649 (.show3 0x100a0a56022400008000159 0x80080000040000020000020c40400402000810092000400480400402000800082400800404822320 0x80080000040000020000020c40400402000810092000400480400402000800082400800404822320) (.show3 0x80800040002000040404020810040c00040000210 0x80800040002000040404020810040c00040000210 0x80800040002000040404020810040c00040000210)) (.fork 256721 (.show3 0x80800040002000050504020810010c00040000210 0x80800040002000050504020810010c00040000210 0x80800040002000050504020810010c00040000210) (.show3 0x80800040002000050504020810010c00040000210 0x80800040002000050504020810010c00040000210 0x80800040002000050504020810010c00040000210))) (.fork 453329 (.fork 387793 (.show3 0x80800040002000040404020810040c00040000210 0x80800040002000040404020810040c00040000210 0x80800040002000040404020810040c00040000210) (.show3 0x2080004896531008400012800198 0x4008000010000020000000080080000100000e81d00a0020100003a03c002000002d1 0x4008000010000020000000080080000100000e8190020020100003a00c002000002d1)) (.fork 516817 (.show3 0x808000400020000c0c04020810020c00040000210 0x808000400020000c0c04020810020c00040000210 0x808000400020000c0c04020810020c00040000210) (.fork 518865 (.show3 0x80800040002000080801020810020a00040000210 0x400800001000002000000008008000010000090120088020100000102a002000002d1 0x80800040002000080801020810020a00040000210) (.show3 0x808000400020000c0c04020810020c00040000210 0x808000400020000c0c04020810020c00040000210 0x808000400020000c0c04020810020c00040000210))))) (.fork 781009 (.fork 649937 (.fork 584657 (.show3 0x4008000010000020000000080080000100000581b0020020100000900c002000002d1 0x4008000010000020000000080080000100000f81f00a0020100000103c002000002d1 0x4008000010000020000000080080000100000381f0020020100000100c002000002d1) (.show3 0x4008000010000020000000080080000100000581b0020020100000900c002000002d1 0x4008000010000020000000080080000100000f81f00a0020100000103c002000002d1 0x4008000010000020000000080080000100000381f0020020100000100c002000002d1)) (.fork 715473 (.show3 0x808000400020000404040208100c0c00040000210 0x808000400020000404040208100c0c00040000210 0x808000400020000404040208100c0c00040000210) (.show3 0x80800040002000040404020810040c00040000210 0x80800040002000040404020810040c00040000210 0x80800040002000040404020810040c00040000210))) (.fork 912081 (.fork 846545 (.show3 0x80800040002000040404020810040c00040000210 0x80800040002000040404020810040c00040000210 0x80800040002000040404020810040c00040000210) (.show3 0x808000400020000c0c040208100e0c00040000210 0x808000400020000c0c040208100e0c00040000210 0x808000400020000c0c040208100e0c00040000210)) (.fork 977617 (.show3 0x80800040002000040404020810040c00040000210 0x80800040002000040404020810040c00040000210 0x80800040002000040404020810040c00040000210) (.fork 1043153 (.show3 0x80800040002000040404020810080c00040000210 0x80800040002000040404020810080c00040000210 0x80800040002000040404020810080c00040000210) (.show3 0x80800040002000040404020810080c00040000210 0x80800040002000040404020810080c00040000210 0x80800040002000040404020810080c00040000210)))))) rfl (by decide +kernel)
theorem r97ed2 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 2) :=
  closeBlock _ (.fork 125650 (.show3 0x4008000010000020000000080080000100000021c40000201000038808002000002d1 0x8080004000200001c110020810c12800044800210 0x4008000010000020000000080080000100000221c40000201000038808002000002d1) (.show3 0x80800040002000010504020810050c00040000210 0x80800040002000010504020810050c00040000210 0x80800040002000010504020810050c00040000210)) rfl (by decide +kernel)
theorem r97ed3 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 3) :=
  closeBlock _ (.fork 387795 (.fork 125139 (.show3 0x4008000010000020000000080080000100000021c40080201000038879002000002d1 0x208000c80a371004400012800198 0x4008000010000020000000080080000100000221c40880201000038879002000002d1) (.fork 125651 (.show3 0x4008000010000020000000080080000100000021c40000201000038808002000002d1 0x8080004000200001c110020810c12800044800210 0x4008000010000020000000080080000100000221c40000201000038808002000002d1) (.show3 0x80800040002000010504020810050c00040000210 0x80800040002000010504020810050c00040000210 0x80800040002000010504020810050c00040000210))) (.fork 582099 (.fork 453331 (.show3 0x20800a08a28a1008400012800198 0x4008000010000020000000080080000100000020040a0020100000083c002000002d1 0x4008000010000020000000080080000100000221c4020020100000880c002000002d1) (.show3 0x80800040002000010b04020810020c00040000210 0x80800040002000010b04020810020c00040000210 0x4008000010000020000000080080000100000221ec020020100000100c002000002d1)) (.fork 582355 (.show3 0x4008000010000020000000080080000100000021e4108020100002c058002000002d1 0x1000800000100000020000004000000800000100000000010004000000080a4022002004000005002800800000353 0x1000800000100000020000004000000800000100000000010004000000880e4022002004000005002800800000353) (.show3 0x4008000010000020000000080080000100000021e4008020100000c018002000002d1 0x4008000010000020000000080080000100000021a40880201000014028002000002d1 0x4008000010000020000000080080000100000221e40080201000004008002000002d1)))) rfl (by decide +kernel)
theorem r97ed4 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed5 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed6 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed7 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed8 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed90 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) 5 0) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000100200400201000009008002000002d1 0x4000800000010000000200000000000800080000001000000041000200000002001000000010208001010202840020001000000100008020000023e1 0x1000080000000100000000200000000400000000800000001000000000000100004000000004000a00050000200040000000040008000c00000005000020000400000004000800800002a463) rfl (by decide +kernel)
theorem r97ed91 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed92 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) 5 2) :=
  closeBlock _ (.fork 582361 (.fork 516825 (.show3 0x20800108d34f1008400012800198 0x4008000010000020000000080080000100000501a00880201000014028002000002d1 0x4008000010000020000000080080000100000301e0008020100000c018002000002d1) (.show3 0x808000400020000a0a01020810020a00040000210 0x4008000010000020000000080080000100000541a8088020100000102a002000002d1 0x4008000010000020000000080080000100000341e8008020100000100a002000002d1)) (.fork 713433 (.show3 0x4008000010000020000000080080000100000301e0008020100000c018002000002d1 0x4008000010000020000000080080000100000501a00880201000014028002000002d1 0x4008000010000020000000080080000100000301e00080201000004008002000002d1) (.show3 0x808000400020000c0d01020810040c00040000210 0x808000400020000c0d01020810040c00040000210 0x808000400020000c0d01020810040c00040000210))) rfl (by decide +kernel)
theorem r97ed93 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed94 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed95 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed96 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed97 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) 5 7) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000010020010020100000a008002000002d1 0x80800040002000080802020810040800040000210 0x80800040002000080802020810040800040000210) rfl (by decide +kernel)
theorem r97ed98 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) 5 8) :=
  closeBlock _ (.fork 583897 (.fork 321753 (.fork 190681 (.fork 125145 (.show3 0x400800001000002000000008008000010000010020000020100000c008002000002d1 0x8080004000200028e810020810e82800044800210 0x4008000010000020000000080080000100000301e0000020100007c008002000002d1) (.show3 0x400800001000002000000008008000010000010020000020100003c008002000002d1 0x8080004000200028e810020810e82800044800210 0x4008000010000020000000080080000100000301e0000020100003c008002000002d1)) (.fork 256217 (.show3 0x4008000010000020000000080080000100000100200000201000008808002000002d1 0x8080004000200028e810020810012800044800210 0x4008000010000020000000080080000100000301e00000201000000808002000002d1) (.show3 0x4008000010000020000000080080000100000100200000201000008808002000002d1 0x8080004000200028e810020810012800044800210 0x4008000010000020000000080080000100000301e00000201000000808002000002d1))) (.fork 452825 (.fork 387289 (.show3 0x20800108124b1008400012800198 0x8080004000200028e810020810e82800044800210 0x4008000010000020000000080080000100000301e0000020100003c008002000002d1) (.show3 0x20800108124b1008400012800198 0x8080004000200028e810020810282800044800210 0x4008000010000020000000080080000100000301e0000020100000c008002000002d1)) (.fork 518361 (.show3 0x4008000010000020000000080080000100000100200000201000009008002000002d1 0x8080004000200028e810020810022800044800210 0x4008000010000020000000080080000100000301e00000201000001008002000002d1) (.show3 0x4008000010000020000000080080000100000100200000201000009008002000002d1 0x8080004000200028e810020810022800044800210 0x4008000010000020000000080080000100000301e00000201000001008002000002d1)))) (.fork 846041 (.fork 714969 (.fork 649433 (.show3 0x8080004000200028e810020810102800044800210 0x8080004000200028e810020810102800044800210 0x4008000010000020000000080080000100000301e00000201000000008002000002d1) (.show3 0x400800001000002000000008008000010000010020000020100000c008002000002d1 0x8080004000200028e810020810282800044800210 0x4008000010000020000000080080000100000301e00000201000004008002000002d1)) (.fork 780505 (.show3 0x8080004000200028e810020810042800044800210 0x8080004000200028e810020810042800044800210 0x4008000010000020000000080080000100000301e00000201000002008002000002d1) (.show3 0x8080004000200028e810020810042800044800210 0x8080004000200028e810020810042800044800210 0x4008000010000020000000080080000100000301e00000201000002008002000002d1))) (.fork 977113 (.fork 911577 (.show3 0x20800108124b1020400012800198 0x8080004000200028e810020810e82800044800210 0x4008000010000020000000080080000100000301e0000020100007c008002000002d1) (.show3 0x20800108124b1020400012800198 0x8080004000200028e810020810e82800044800210 0x4008000010000020000000080080000100000301e0000020100003c008002000002d1)) (.fork 1042649 (.show3 0x400800001000002000000008008000010000010020000020100000c008002000002d1 0x8080004000200028e810020810082800044800210 0x4008000010000020000000080080000100000301e00000201000004008002000002d1) (.show3 0x400800001000002000000008008000010000010020000020100000c008002000002d1 0x8080004000200028e810020810082800044800210 0x4008000010000020000000080080000100000301e00000201000004008002000002d1))))) rfl (by decide +kernel)
theorem r97ed99 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed9a : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) 5 10) :=
  closeBlock _ (.fork 584409 (.fork 322265 (.fork 191193 (.fork 125657 (.show3 0x808000400020000c0c040208101e0c00040000210 0x808000400020000c0c040208101e0c00040000210 0x808000400020000c0c040208101e0c00040000210) (.show3 0x808000400020000c0c040208100c0c00040000210 0x808000400020000c0c040208100c0c00040000210 0x808000400020000c0c040208100c0c00040000210)) (.fork 256729 (.show3 0x808000400020000c0c04020810010c00040000210 0x808000400020000c0c04020810010c00040000210 0x808000400020000c0c04020810010c00040000210) (.show3 0x808000400020000c0c04020810010c00040000210 0x808000400020000c0c04020810010c00040000210 0x808000400020000c0c04020810010c00040000210))) (.fork 453337 (.fork 387801 (.show3 0x808000400020000c0c040208100c0c00040000210 0x808000400020000c0c040208100c0c00040000210 0x808000400020000c0c040208100c0c00040000210) (.show3 0x808000400020000c0c040208102c0c00040000210 0x808000400020000c0c040208102c0c00040000210 0x808000400020000c0c040208102c0c00040000210)) (.fork 518873 (.show3 0x808000400020000c0c04020810020c00040000210 0x808000400020000c0c04020810020c00040000210 0x808000400020000c0c04020810020c00040000210) (.show3 0x808000400020000c0c04020810020c00040000210 0x808000400020000c0c04020810020c00040000210 0x808000400020000c0c04020810020c00040000210)))) (.fork 846553 (.fork 715481 (.fork 649945 (.show3 0x808000400020000c0c04020810120c00040000210 0x808000400020000c0c04020810120c00040000210 0x808000400020000c0c04020810120c00040000210) (.show3 0x808000400020000c0c040208100c0c00040000210 0x808000400020000c0c040208100c0c00040000210 0x808000400020000c0c040208100c0c00040000210)) (.fork 781017 (.show3 0x808000400020000c0c04020810040c00040000210 0x808000400020000c0c04020810040c00040000210 0x808000400020000c0c04020810040c00040000210) (.show3 0x808000400020000c0c04020810040c00040000210 0x808000400020000c0c04020810040c00040000210 0x808000400020000c0c04020810040c00040000210))) (.fork 977625 (.fork 912089 (.show3 0x808000400020000c0c040208100e0c00040000210 0x808000400020000c0c040208100e0c00040000210 0x808000400020000c0c040208100e0c00040000210) (.show3 0x808000400020000c0c040208100c0c00040000210 0x808000400020000c0c040208100c0c00040000210 0x808000400020000c0c040208100c0c00040000210)) (.fork 1043161 (.show3 0x808000400020000c0c04020810080c00040000210 0x808000400020000c0c04020810080c00040000210 0x808000400020000c0c04020810080c00040000210) (.show3 0x808000400020000c0c04020810080c00040000210 0x808000400020000c0c04020810080c00040000210 0x808000400020000c0c04020810080c00040000210))))) rfl (by decide +kernel)
theorem r97ed9b : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed9c : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed9d : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed9e : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed9f : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed9 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 9) :=
  cases16 _ 5 (by decide) r97ed90 r97ed91 r97ed92 r97ed93 r97ed94 r97ed95 r97ed96 r97ed97 r97ed98 r97ed99 r97ed9a r97ed9b r97ed9c r97ed9d r97ed9e r97ed9f
theorem r97eda : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 10) :=
  closeBlock _ (.show3 0x80080000040000020000000480c20000200810082c80c00480c80c0200080001004080044c802320 0x20008000000100080004000000001000001040010008000400400800000000104008000080004200020000000010040010024423b8 0x1000080000000100000000200000000400000000800000001000000000000100004000000002000b000180002000400000005c000c000820000000800020000400000000000800800002a463) rfl (by decide +kernel)
theorem r97edb : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97edc : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97edd : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ede : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97edf : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ed : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 13) :=
  cases16 _ 7 (by decide) r97ed0 r97ed1 r97ed2 r97ed3 r97ed4 r97ed5 r97ed6 r97ed7 r97ed8 r97ed9 r97eda r97edb r97edc r97edd r97ede r97edf
theorem r97ee : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ef : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97e : dead (revise (revise (revise (seed 4) 0 9) 4 7) 3 14) :=
  cases16 _ 6 (by decide) r97e0 r97e1 r97e2 r97e3 r97e4 r97e5 r97e6 r97e7 r97e8 r97e9 r97ea r97eb r97ec r97ed r97ee r97ef
theorem r97f00 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f01 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) 1 1) :=
  closeBlock _ (.fork 129543 (.fork 129038 (.fork 129030 (.fork 128262 (.show3 0x4008000010000020000000080080000100000023e40080201000038879002000002d1 0x208009c10a30d004400016800198 0x4008000010000020000000080080000100000223e40880201000038879002000002d1) (.show3 0x400800001000002000000008008000010000004200010020100003d008002000002d1 0x20800d010a38d004400016800198 0x400800001000002000000008008000010000024200090020100003d028002000002d1)) (.fork 129031 (.show3 0x400800001000002000000008008000010000004200000020100003d008002000002d1 0x80800040002000029010020810ca2800044800210 0x400800001000002000000008008000010000024200000020100003d008002000002d1) (.show3 0x400800001000002000000008008000010000004200000020100003d008002000002d1 0x80800040002000029010020810ca2800044800210 0x400800001000002000000008008000010000024200000020100003d008002000002d1))) (.fork 129538 (.fork 129039 (.show3 0x80800040002000088010020810c82800044800210 0x80800040002000088010020810c82800044800210 0x80800040002000088010020810c82800044800210) (.show3 0x80800040002000088010020810c82800044800210 0x80800040002000088010020810c82800044800210 0x80800040002000088010020810c82800044800210)) (.fork 129542 (.show3 0x80800040002000010e04020810050c00040000210 0x80800040002000010e04020810050c00040000210 0x80800040002000010e04020810050c00040000210) (.show3 0x400800001000002000000008008000010000004208020020100003f00c002000002d1 0x808000400020000212040208100e0c00040000210 0x400800001000002000000008008000010000024208020020100003f00c002000002d1)))) (.fork 130055 (.fork 129550 (.fork 129544 (.show3 0x400800001000002000000008008000010000004208020020100003f00c002000002d1 0x808000400020000212040208100e0c00040000210 0x400800001000002000000008008000010000024208020020100003f00c002000002d1) (.show3 0x400800001000002000000008008000010000004208020020100003f00c002000002d1 0x4008000010000020000000080080000100000042080a0020100003f03c002000002d1 0x400800001000002000000008008000010000024208020020100003f00c002000002d1)) (.fork 129551 (.show3 0x808000400020000802040208100c0c00040000210 0x808000400020000802040208100c0c00040000210 0x808000400020000802040208100c0c00040000210) (.show3 0x808000400020000802040208100c0c00040000210 0x808000400020000802040208100c0c00040000210 0x808000400020000802040208100c0c00040000210))) (.fork 130568 (.fork 130567 (.show3 0x400800001000002000000008008000010000004200000020100003d008002000002d1 0x80800040002000029090020810ca2800044800210 0x400800001000002000000008008000010000024200000020100003d008002000002d1) (.show3 0x400800001000002000000008008000010000004200040020100003d00a002000002d1 0x4008000010000020000000080080000100000042000c0020100002502a002000002d1 0x400800001000002000000008008000010000024200040020100003d01a002000002d1)) (.fork 130570 (.show3 0x80800040002000908008020810f09800044800210 0x80800040002000908008020810f09800044800210 0x80800040002000908008020810f09800044800210) (.show3 0x808000400020000402080208100c0c00040000210 0x808000400020000402080208100c0c00040000210 0x808000400020000402080208100c0c00040000210))))) rfl (by decide +kernel)
theorem r97f02 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f03 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f04 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f05 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) 1 5) :=
  closeBlock _ (.show3 0x80800040002000088048020810288800044800210 0x80800040002000088048020810288800044800210 0x80800040002000088048020810288800044800210) rfl (by decide +kernel)
theorem r97f06 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f07 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f08 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) 1 8) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000002200108020100002c058002000002d1 0x808000400020000180a1020810d8d800044800210 0x808000400020000180a1020810d8d800044800210) rfl (by decide +kernel)
theorem r97f09 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f0a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f0b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f0c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f0d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) 1 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f0e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) 1 14) :=
  closeBlock _ (.fork 979208 (.show3 0x400800001000002000000008008000010000004200110020100000c048002000002d1 0x80800040002000020002020810080800040000210 0x80800040002000020002020810080800040000210) (.show3 0x8080004000200010805002081008a800044800210 0x8080004000200010805002081008a800044800210 0x8080004000200010805002081008a800044800210)) rfl (by decide +kernel)
theorem r97f0f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f0 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 0) :=
  cases16 _ 1 (by decide) r97f00 r97f01 r97f02 r97f03 r97f04 r97f05 r97f06 r97f07 r97f08 r97f09 r97f0a r97f0b r97f0c r97f0d r97f0e r97f0f
theorem r97f10 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f11 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) 1 1) :=
  closeBlock _ (.fork 129560 (.fork 128794 (.show3 0x4008000010000020000000080080000100000021c40080201000038879002000002d1 0x208009c10a30d004400016800198 0x4008000010000020000000080080000100000221c40880201000038879002000002d1) (.fork 129554 (.show3 0x4008000010000020000000080080000100000081b8010020100003f008002000002d1 0x80800040002000040e020208100e0800040000210 0x4008000010000020000000080080000100000281f8010020100003f008002000002d1) (.show3 0x80800040002000010504020810050c00040000210 0x80800040002000010504020810050c00040000210 0x80800040002000010504020810050c00040000210))) (.fork 129567 (.fork 129566 (.show3 0x4008000010000020000000080080000100000041b8020020100003f00c002000002d1 0x4008000010000020000000080080000100000041f80a0020100003f03c002000002d1 0x4008000010000020000000080080000100000241f8020020100003f00c002000002d1) (.show3 0x80800040002000080c040208100c0c00040000210 0x80800040002000080c040208100c0c00040000210 0x80800040002000080c040208100c0c00040000210)) (.fork 130584 (.show3 0x80800040002000080c040208100c0c00040000210 0x80800040002000080c040208100c0c00040000210 0x80800040002000080c040208100c0c00040000210) (.show3 0x80800040002000f0f008020810f0f800044800210 0x80800040002000f0f008020810f0f800044800210 0x80800040002000f0f008020810f0f800044800210)))) rfl (by decide +kernel)
theorem r97f12 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f13 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) 1 3) :=
  closeBlock _ (.fork 261400 (.show3 0x208000410a209008400016800198 0x208000410a209008400016800198 0x10884421004400008000159) (.show3 0x102050ce038400008000159 0x100020061084400000804020410004c600310400008000226b 0x800800000400000200000f99001200002008100001f99100f99f990200800000104880044c802320)) rfl (by decide +kernel)
theorem r97f14 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f15 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) 1 5) :=
  closeBlock _ (.fork 391198 (.fork 390163 (.show3 0x80800040002000084801020810282800040000210 0x80800040002000084801020810282800040000210 0x80800040002000084801020810282800040000210) (.show3 0x208000810a209008400016800198 0x208000810a209008400016800198 0x208000810a209008400016800198)) (.fork 391710 (.show3 0x80800040002000084810020810282800040000210 0x80800040002000084810020810282800040000210 0x80800040002000084810020810282800040000210) (.fork 392728 (.show3 0x80800040002000084c04020810280c00040000210 0x80800040002000084c04020810280c00040000210 0x80800040002000084c04020810280c00040000210) (.show3 0x80800040002000f0f008020810f0f800044800210 0x80800040002000f0f008020810f0f800044800210 0x80800040002000f0f008020810f0f800044800210)))) rfl (by decide +kernel)
theorem r97f16 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f17 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f18 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) 1 8) :=
  closeBlock _ (.fork 589335 (.fork 588831 (.show3 0x80080000040000020000000420020000200810082c80c00480c80c0200800001004880040c802320 0x100020060214888000804a204020040a00008400008000226b 0x10a84252808400008000159) (.show3 0x800800000400000200000008200200002008100e88c88080c88e880200800001004880040c802320 0x100080000010000002000000400000080000010000000001000400000040020030002004000001002800800000353 0x100008000000010000000020000000000002000080000000100000000200000000400000000040000000000002000400003ff11df8800c077e23ff100020004000000000000880800c802462)) (.fork 589336 (.show3 0x4008000010000020000000080080000100000041a8040020100003d00a002000002d1 0x4008000010000020000000080080000100000041280c0020100002502a002000002d1 0x4008000010000020000000080080000100000241e8040020100003d01a002000002d1) (.fork 589338 (.show3 0x80800040002000f0f008020810f0f800044800210 0x80800040002000f0f008020810f0f800044800210 0x80800040002000f0f008020810f0f800044800210) (.show3 0x4008000010000020000000080080000100000081b0040020100003e00c002000002d1 0x4008000010000020000000080080000100000081f00c0020100003e02c002000002d1 0x4008000010000020000000080080000100000281f0040020100003e01c002000002d1)))) rfl (by decide +kernel)
theorem r97f19 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f1a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) 1 10) :=
  closeBlock _ (.fork 720144 (.fork 719888 (.show3 0x1008421a028400008000159 0x80800040002000020202020810040800040000210 0x80800040002000020202020810040800040000210) (.show3 0x80800040002000525210020810042800040000210 0x80800040002000525210020810042800040000210 0x4008000010000020000000080080000100000240480000201000002008002000002d1)) (.fork 720408 (.show3 0x200800000041020090941000404000410202000400094040001020222a8 0x200800000041020090941000404000410202000400094040001020222a8 0x200800000041020090941000404000410202000400094040001020222a8) (.show3 0x4008000010000020000000080080000100000d01a0040020100000a068002000002d1 0x4008000010000020000000080080000100000f01e00c00201000002078002000002d1 0x4008000010000020000000080080000100000f01e00400201000002078002000002d1))) rfl (by decide +kernel)
theorem r97f1b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) 1 11) :=
  closeBlock _ (.fork 785688 (.show3 0x4008000010000020000000080080000100000100a0040020100000a008002000002d1 0x20800d810a289088400016800198 0x4008000010000020000000080080000100000301e00c00201000002038002000002d1) (.fork 785946 (.show3 0x8080004000200090f0e002081004c800044800210 0x8080004000200090f0e002081004c800044800210 0x8080004000200090f0e002081004c800044800210) (.show3 0x80800040002000040c08020810040c00040000210 0x80800040002000040c08020810040c00040000210 0x80800040002000040c08020810040c00040000210))) rfl (by decide +kernel)
theorem r97f1c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) 1 12) :=
  closeBlock _ (.fork 850462 (.show3 0x1020484e030400008000159 0x8080004000200008c810020810c82800044800210 0x400080000001000000020000000000080008000000100000000105c20000000200100000384000002101c200000020010000007840088020000023e1) (.show3 0x80800040002000080c040208100e0c00040000210 0x80800040002000080c040208100e0c00040000210 0x80800040002000080c040208100e0c00040000210)) rfl (by decide +kernel)
theorem r97f1d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) 1 13) :=
  closeBlock _ (.show3 0x80800040002000080c040208100c0c00040000210 0x80800040002000080c040208100c0c00040000210 0x80800040002000080c040208100c0c00040000210) rfl (by decide +kernel)
theorem r97f1e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) 1 14) :=
  closeBlock _ (.show3 0x80800040002000080c04020810080c00040000210 0x80800040002000080c04020810080c00040000210 0x80800040002000080c04020810080c00040000210) rfl (by decide +kernel)
theorem r97f1f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) 1 15) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000100a0040020100000c008002000002d1 0x20800d810a289088400016800198 0x4008000010000020000000080080000100000301e00c00201000004038002000002d1) rfl (by decide +kernel)
theorem r97f1 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 1) :=
  cases16 _ 1 (by decide) r97f10 r97f11 r97f12 r97f13 r97f14 r97f15 r97f16 r97f17 r97f18 r97f19 r97f1a r97f1b r97f1c r97f1d r97f1e r97f1f
theorem r97f2 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f30 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) 5 0) :=
  closeBlock _ (.fork 978999 (.show3 0x80800040002000200101020810080800040000210 0x80800040002000200101020810080800040000210 0x80800040002000200101020810080800040000210) (.show3 0x400800001000002000000008008000010000004004008020100000c018002000002d1 0x80800040002000020101020810080800040000210 0x80800040002000020101020810080800040000210)) rfl (by decide +kernel)
theorem r97f31 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) 5 1) :=
  closeBlock _ (.fork 586042 (.fork 389433 (.fork 389428 (.show3 0x208000c306209008400016800198 0x4008000010000020000000080080000100000020042880201000000829002000002d1 0x4008000010000020000000080080000100000220043880201000008879002000002d1) (.show3 0x2080008306209008400016800198 0x4008000010000020000000080080000100000020042880201000000829002000002d1 0x2080008306209008400016800198)) (.fork 389436 (.show3 0x208001030630d008400016800198 0x4008000010000020000000080080000100000d00043c00201000034068002000002d1 0x4008000010000020000000080080000100000f00043c0020100003c078002000002d1) (.fork 586034 (.show3 0x2080020b06a29008400016800198 0x8008000004000002000008000104000200801008008008000108000200800002000800044c822320 0x10084020022a040000404040ec20081500040400008000226b) (.show3 0x400800001000002000000008008000010000002004108020100002c058002000002d1 0x100080000010000002000000400000080000010000000001000400000008004022002004000005002800800000353 0x10884212008400008000159)))) (.fork 586046 (.fork 586043 (.show3 0x800800000400000200000004001200002008100f3cf3c004010f3c0200800001004880044c802320 0x100020420214888000804a244420040a00008400008400226b 0x10a84252808400008000159) (.show3 0x800800000400000200000004001200002008100ffffff040010fff0200800001004880044c802320 0x1000204202140a00008040a44420140a00008400008400226b 0x10a84252808400008000159)) (.fork 586047 (.show3 0x8008000004000002000000080012000020081008188180080108180200800001004880044c802320 0x1008a0420214888000804a244420040a00008400008400226b 0x10a84252808400008000159) (.fork 717104 (.show3 0x800800000400000200000008001200002008100f99f99080010f990200800001004880044c802320 0x1000804202100800008040244420040200008400008400226b 0x10a84252808400008000159) (.show3 0x1008421a028400008000159 0x80800040002000030103020810040c00040000210 0x80800040002000030103020810040c00040000210))))) rfl (by decide +kernel)
theorem r97f32 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) 5 2) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000f0004008020100003c078002000002d1 0x4008000010000020000000080080000100000d00040880201000034068002000002d1 0x4008000010000020000000080080000100000f0004008020100003c078002000002d1) rfl (by decide +kernel)
theorem r97f33 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) 5 3) :=
  closeBlock _ (.fork 914232 (.show3 0x80800040002000c00101020810e0e800044800210 0x80800040002000c00101020810e0e800044800210 0x80800040002000c00101020810e0e800044800210) (.show3 0x4008000010000020000000080080000100000f0004008020100003c078002000002d1 0x4008000010000020000000080080000100000d00040880201000034068002000002d1 0x4008000010000020000000080080000100000f0004008020100003c078002000002d1)) rfl (by decide +kernel)
theorem r97f34 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) 5 4) :=
  closeBlock _ (.show3 0x80800040002000c00101020810e0e800044800210 0x80800040002000c00101020810e0e800044800210 0x80800040002000c00101020810e0e800044800210) rfl (by decide +kernel)
theorem r97f35 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) 5 5) :=
  closeBlock _ (.fork 259376 (.show3 0x4008000010000020000000080080000100000020040080201000038879002000002d1 0x208009c30a30d004400016800198 0x4008000010000020000000080080000100000220040880201000038879002000002d1) (.fork 980285 (.show3 0x208000420a209008400012800198 0x208000420a209008400012800198 0x10888421004400008000159) (.show3 0x80800040002000080128020810084800040000210 0x80800040002000080128020810084800040000210 0x80800040002000080128020810084800040000210))) rfl (by decide +kernel)
theorem r97f36 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f37 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f38 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f39 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) 5 9) :=
  closeBlock _ (.fork 719152 (.show3 0x8080004000200001010b020810020b00040000210 0x4008000010000020000000080080000100000020043d8020100000106b002000002d1 0x4008000010000020000000080080000100000220043d8020100000107b002000002d1) (.show3 0x1009084a028400008000159 0x200800000044010040901001004000440102001000090040001020222a8 0x10890842008400008000159)) rfl (by decide +kernel)
theorem r97f3a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f3b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f3c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f3d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) 5 13) :=
  closeBlock _ (.show3 0x2080010c22c31008400016800198 0x1000221210844000004040263100044200004400008400226b 0x800800000400000200000f99001200002008100001f99100010f990200800000104880044c802320) rfl (by decide +kernel)
theorem r97f3e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) 5 14) :=
  closeBlock _ (.show3 0x80800040002000c00108020810e0c800044800210 0x80800040002000c00108020810e0c800044800210 0x80800040002000c00108020810e0c800044800210) rfl (by decide +kernel)
theorem r97f3f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f3 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 3) :=
  cases16 _ 5 (by decide) r97f30 r97f31 r97f32 r97f33 r97f34 r97f35 r97f36 r97f37 r97f38 r97f39 r97f3a r97f3b r97f3c r97f3d r97f3e r97f3f
theorem r97f4 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f50 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f51 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) 7 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f52 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f53 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) 7 3) :=
  closeBlock _ (.fork 389459 (.show3 0x2008000000402020892250000404224202028922400004400010a0022a8 0x2080024222925004400012800198 0x2008000000402020892250000404224202028922400004400010a0022a8) (.fork 851283 (.show3 0x208000c206209008400012800198 0x4008000010000020000000080080000100000020042880201000000829002000002d1 0x4008000010000020000000080080000100000220443880201000008879002000002d1) (.show3 0x2080020222821020400012800198 0x2080020222821020400012800198 0x2080020222821020400012800198))) rfl (by decide +kernel)
theorem r97f54 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f55 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f56 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f57 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f58 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) 7 8) :=
  closeBlock _ (.show3 0x2080010212411020400012800198 0x4008000010000020000000080080000100000d01a00880201000034068002000002d1 0x4008000010000020000000080080000100000f01e0008020100003c078002000002d1) rfl (by decide +kernel)
theorem r97f59 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f5a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f5b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f5c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f5d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f5e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f5f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f5 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 5) :=
  cases16 _ 7 (by decide) r97f50 r97f51 r97f52 r97f53 r97f54 r97f55 r97f56 r97f57 r97f58 r97f59 r97f5a r97f5b r97f5c r97f5d r97f5e r97f5f
theorem r97f6 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f7 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f80 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f81 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) 5 1) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000000001400201000009048002000002d1 0x80800040002000e090e802081002e800044800210 0x80800040002000e090e802081002e800044800210) rfl (by decide +kernel)
theorem r97f82 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f83 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) 5 3) :=
  closeBlock _ (.fork 127886 (.show3 0x80800040002000e0f801020810e0e800044800210 0x80800040002000e0f801020810e0e800044800210 0x80800040002000e0f801020810e0e800044800210) (.fork 914306 (.show3 0x4008000010000020000000080080000100000101e0008020100003c078002000002d1 0x4008000010000020000000080080000100000101a00880201000024068002000002d1 0x4008000010000020000000080080000100000301e0008020100003c078002000002d1) (.show3 0x4008000010000020000000080080000100000021e40080201000038879002000002d1 0x4008000010000020000000080080000100000021a40880201000020869002000002d1 0x4008000010000020000000080080000100000221e40080201000038879002000002d1))) rfl (by decide +kernel)
theorem r97f84 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f85 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) 5 5) :=
  closeBlock _ (.show3 0x808000400020008090a0020810084800044800210 0x808000400020008090a0020810084800044800210 0x808000400020008090a0020810084800044800210) rfl (by decide +kernel)
theorem r97f86 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f87 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f88 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f89 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) 5 9) :=
  closeBlock _ (.fork 981378 (.show3 0x4008000010000020000000080080000100000023ec3d8020100000907b002000002d1 0x4008000010000020000000080080000100000023ac3d8020100000106b002000002d1 0x4008000010000020000000080080000100000223ec3d8020100000107b002000002d1) (.show3 0x80800040002000011909020810080900040000210 0x4008000010000020000000080080000100000023a43c80201000004069002000002d1 0x4008000010000020000000080080000100000223e43c80201000004079002000002d1)) rfl (by decide +kernel)
theorem r97f8a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f8b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f8c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f8d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) 5 13) :=
  closeBlock _ (.fork 720257 (.show3 0x200800001000420040201000404010004202002000004040001460222a8 0x1021304c002400008000159 0x200800001000420040201000404010004202002000004040001460222a8) (.fork 982401 (.show3 0x80800040002000e090e002081004c800044800210 0x80800040002000e090e002081004c800044800210 0x80800040002000e090e002081004c800044800210) (.show3 0x80800040002000801020020810084800040000210 0x80800040002000801020020810084800040000210 0x80800040002000801020020810084800040000210))) rfl (by decide +kernel)
theorem r97f8e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f8f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f8 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 8) :=
  cases16 _ 5 (by decide) r97f80 r97f81 r97f82 r97f83 r97f84 r97f85 r97f86 r97f87 r97f88 r97f89 r97f8a r97f8b r97f8c r97f8d r97f8e r97f8f
theorem r97f90 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f91 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) 5 1) :=
  closeBlock _ (.show3 0x100080000010000002000000400000080000010000000001000400000050028054002004000002800a00800000353 0x80080000040000020000002008002002008010000408008008002002008000000408000400022320 0x1089025280a400008000159) rfl (by decide +kernel)
theorem r97f92 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f93 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f94 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f95 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) 5 5) :=
  closeBlock _ (.show3 0x808000400020008048a0020810084800040000210 0x808000400020008048a0020810084800040000210 0x808000400020008048a0020810084800040000210) rfl (by decide +kernel)
theorem r97f96 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f97 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f98 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f99 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) 5 9) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000004028050020100000c00a002000002d1 0x4008000010000020000000080080000100000041a83d0020100000406a002000002d1 0x80800040002000020a0a020810080a00040000210) rfl (by decide +kernel)
theorem r97f9a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f9b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f9c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f9d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f9e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) 5 14) :=
  closeBlock _ (.show3 0x80800040002000c0c808020810e0c800044800210 0x80800040002000c0c808020810e0c800044800210 0x80800040002000c0c808020810e0c800044800210) rfl (by decide +kernel)
theorem r97f9f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f9 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 9) :=
  cases16 _ 5 (by decide) r97f90 r97f91 r97f92 r97f93 r97f94 r97f95 r97f96 r97f97 r97f98 r97f99 r97f9a r97f9b r97f9c r97f9d r97f9e r97f9f
theorem r97fa : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97fb : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97fc : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 12) :=
  closeBlock _ (.fork 981185 (.fork 457409 (.show3 0x808000400020008880a802081002c800044800210 0x808000400020008880a802081002c800044800210 0x808000400020008880a802081002c800044800210) (.show3 0x400800001000002000000008008000010000058008020020100000900c002000002d1 0x808000400020000c1204020810020c00040000210 0x400800001000002000000008008000010000038008020020100000100c002000002d1)) (.fork 981697 (.show3 0x80800040002000400010020810082800040000210 0x80800040002000400010020810082800040000210 0x80800040002000400010020810082800040000210) (.show3 0x80800040002000041204020810080c00040000210 0x80800040002000041204020810080c00040000210 0x80800040002000041204020810080c00040000210))) rfl (by decide +kernel)
theorem r97fd0 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97fd1 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) 7 1) :=
  closeBlock _ (.fork 981713 (.show3 0x80800040002000408010020810082800044800210 0x80800040002000408010020810082800044800210 0x80800040002000408010020810082800044800210) (.show3 0x80800040002000040404020810080c00040000210 0x80800040002000040404020810080c00040000210 0x80800040002000040404020810080c00040000210)) rfl (by decide +kernel)
theorem r97fd2 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97fd3 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) 7 3) :=
  closeBlock _ (.show3 0x208000c80630d008400012800198 0x4008000010000020000000080080000100000020042880201000000829002000002d1 0x4008000010000020000000080080000100000221c43880201000008879002000002d1) rfl (by decide +kernel)
theorem r97fd4 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97fd5 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97fd6 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97fd7 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97fd8 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) 7 8) :=
  closeBlock _ (.show3 0x80800040002000f0e0f802081002f800044800210 0x80800040002000f0e0f802081002f800044800210 0x80800040002000f0e0f802081002f800044800210) rfl (by decide +kernel)
theorem r97fd9 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97fda : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) 7 10) :=
  closeBlock _ (.show3 0x80080000040000020000000480c20000200810082c80c00480c80c0200800001004880044c802320 0x100020220315888000804a22002004aa0000840000a080226b 0x10aa025a808400008000159) rfl (by decide +kernel)
theorem r97fdb : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) 7 11) :=
  closeBlock _ (.show3 0x800800000400000200000004200200002008100eeeecc040eccecc0200800001004880040c802320 0x1000202202140a00008040a20020140a00008400008000226b 0x10aa025a808400008000159) rfl (by decide +kernel)
theorem r97fdc : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97fdd : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97fde : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97fdf : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97fd : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 13) :=
  cases16 _ 7 (by decide) r97fd0 r97fd1 r97fd2 r97fd3 r97fd4 r97fd5 r97fd6 r97fd7 r97fd8 r97fd9 r97fda r97fdb r97fdc r97fdd r97fde r97fdf
theorem r97fe : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97ff : dead (revise (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r97f : dead (revise (revise (revise (seed 4) 0 9) 4 7) 3 15) :=
  cases16 _ 6 (by decide) r97f0 r97f1 r97f2 r97f3 r97f4 r97f5 r97f6 r97f7 r97f8 r97f9 r97fa r97fb r97fc r97fd r97fe r97ff
theorem r97 : dead (revise (revise (seed 4) 0 9) 4 7) :=
  cases16 _ 3 (by decide) r970 r971 r972 r973 r974 r975 r976 r977 r978 r979 r97a r97b r97c r97d r97e r97f
#print axioms r97
end SmallRun.Regular
