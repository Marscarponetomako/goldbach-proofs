import RegularGate
namespace SmallRun.Regular
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
theorem rb40 : dead (revise (revise (revise (seed 4) 0 11) 4 4) 3 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb410 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb411 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb412 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4130 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4131 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4132 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4133 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4134 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) 1 4) :=
  closeBlock _ (.fork 267239 (.show3 0x80800040002000080201040110040400040000210 0x80800040002000080201040110040400040000210 0x80800040002000080201040110040400040000210) (.show3 0x80800040002000020801040110040400040000210 0x80800040002000020801040110040400040000210 0x80800040002000020801040110040400040000210)) rfl (by decide +kernel)
theorem rb4135 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4136 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4137 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4138 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4139 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb413a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb413b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb413c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb413d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) 1 13) :=
  closeBlock _ (.show3 0x20800ec2ec205023b00010800198 0x4008000010000020000000080080000100000081c4088840e200038804002000002d1 0x400800001000002000000008008000010000028184008840c200030804002000002d1) rfl (by decide +kernel)
theorem rb413e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb413f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb413 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 3) :=
  cases16 _ 1 (by decide) rb4130 rb4131 rb4132 rb4133 rb4134 rb4135 rb4136 rb4137 rb4138 rb4139 rb413a rb413b rb413c rb413d rb413e rb413f
theorem rb414 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb415 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb416 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb417 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb418 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb419 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb41a : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb41b : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 11) :=
  closeBlock _ (.fork 858901 (.fork 72679 (.show3 0x80800040002000080204000410040400040000210 0x80800040002000080204000410040400040000210 0x80800040002000080204000410040400040000210) (.show3 0x80800040002000020804000410040400040000210 0x80800040002000020804000410040400040000210 0x80800040002000020804000410040400040000210)) (.fork 858981 (.show3 0x80800040002000248404808410440400046800210 0x80800040002000248404808410440400046800210 0x80800040002000248404808410440400046800210) (.fork 859125 (.show3 0x80800040002000240204808410c40400042800210 0x80800040002000240204808410c40400042800210 0x80800040002000240204808410c40400042800210) (.show3 0x80800040002000a4080480c410e40400042800210 0x80800040002000a4080480c410e40400042800210 0x80800040002000a4080480c410e40400042800210)))) rfl (by decide +kernel)
theorem rb41c : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 12) :=
  closeBlock _ (.show3 0x208000c320205008300010000198 0x208000c320205008300010000198 0x208000c320205008300010000198) rfl (by decide +kernel)
theorem rb41d : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 13) :=
  closeBlock _ (.show3 0x80800040002000088008804810a80400046800210 0x80800040002000088008804810a80400046800210 0x80800040002000088008804810a80400046800210) rfl (by decide +kernel)
theorem rb41e : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 14) :=
  closeBlock _ (.fork 597559 (.fork 73431 (.show3 0x80800040002000020108050d10050400040000210 0x4008000010000020000000080080000100000040040c00503a00002804002000002d1 0x80800040002000020108050d10050400040000210) (.fork 532023 (.show3 0x4008000010000020000000080080000100000041a8040ea0d40003d004002000002d1 0x4008000010000020000000080080000100000041e80c0fa0f40003d004002000002d1 0x4008000010000020000000080080000100000241e8040fa0f40003d004002000002d1) (.show3 0x80800040002000020108050d10050400040000210 0x4008000010000020000000080080000100000040040c00503a00002804002000002d1 0x80800040002000020108050d10050400040000210))) (.fork 859701 (.show3 0x80800040002000020108010810020400040000210 0x4008000010000020000000080080000100000040040c0814b000091004002000002d1 0x80800040002000020108010810020400040000210) (.fork 859703 (.show3 0x80800040002000200108818810400400046800210 0x80800040002000200108818810400400046800210 0x80800040002000200108818810400400046800210) (.show3 0x400800001000002000000008008000010000004004040810d40003d004002000002d1 0x4008000010000020000000080080000100000040040c0810f40003d004002000002d1 0x400800001000002000000008008000010000024004040810f40003d004002000002d1)))) rfl (by decide +kernel)
theorem rb41f0 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) 6 0) :=
  closeBlock _ (.fork 335627 (.fork 335619 (.show3 0x2080044188205008100010000198 0x4008000010000020000000080080000100000022100c0840f200030804002000002d1 0x2080044188205008100010000198) (.show3 0x208000c10c205008300010000198 0x208000c10c205008300010000198 0x208000c10c205008300010000198)) (.fork 335630 (.show3 0x80800040002000048008804810a40400046800210 0x80800040002000048008804810a40400046800210 0x80800040002000048008804810a40400046800210) (.show3 0x80800040002000088008804810a80400046800210 0x80800040002000088008804810a80400046800210 0x80800040002000088008804810a80400046800210))) rfl (by decide +kernel)
theorem rb41f1 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) 6 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb41f2 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb41f3 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) 6 3) :=
  closeBlock _ (.show3 0x80800040002000200108818810400400046800210 0x80800040002000200108818810400400046800210 0x80800040002000200108818810400400046800210) rfl (by decide +kernel)
theorem rb41f4 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb41f5 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb41f6 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb41f7 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb41f8 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb41f9 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) 6 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb41fa : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb41fb : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb41fc : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb41fd : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb41fe : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb41ff : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb41f : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) 5 15) :=
  cases16 _ 6 (by decide) rb41f0 rb41f1 rb41f2 rb41f3 rb41f4 rb41f5 rb41f6 rb41f7 rb41f8 rb41f9 rb41fa rb41fb rb41fc rb41fd rb41fe rb41ff
theorem rb41 : dead (revise (revise (revise (seed 4) 0 11) 4 4) 3 1) :=
  cases16 _ 5 (by decide) rb410 rb411 rb412 rb413 rb414 rb415 rb416 rb417 rb418 rb419 rb41a rb41b rb41c rb41d rb41e rb41f
theorem rb42 : dead (revise (revise (revise (seed 4) 0 11) 4 4) 3 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb43 : dead (revise (revise (revise (seed 4) 0 11) 4 4) 3 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb44 : dead (revise (revise (revise (seed 4) 0 11) 4 4) 3 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb45 : dead (revise (revise (revise (seed 4) 0 11) 4 4) 3 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb46 : dead (revise (revise (revise (seed 4) 0 11) 4 4) 3 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb47 : dead (revise (revise (revise (seed 4) 0 11) 4 4) 3 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb48 : dead (revise (revise (revise (seed 4) 0 11) 4 4) 3 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb49 : dead (revise (revise (revise (seed 4) 0 11) 4 4) 3 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4a : dead (revise (revise (revise (seed 4) 0 11) 4 4) 3 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4b : dead (revise (revise (revise (seed 4) 0 11) 4 4) 3 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c0 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c10 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c11 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c12 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) 5 2) :=
  closeBlock _ (.show3 0x80800040002000f79501809410020400046800210 0x10406224010800008000159 0x10008000001000000200000040000008000001000000000100040000ffbc114003000822000000400400806800353) rfl (by decide +kernel)
theorem rb4c13 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) 5 3) :=
  closeBlock _ (.fork 508690 (.show3 0x2080028128221008a00010000198 0x2080028128221008a00010000198 0x2080028128221008a00010000198) (.show3 0x80800040002000010501000410020400040000210 0x4008000010000020000000080080000100000020540880000800001004002000002d1 0x4008000010000020000000080080000100000220140080000800001004002000002d1)) rfl (by decide +kernel)
theorem rb4c14 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c15 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c16 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c17 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c18 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c19 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c1a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c1b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) 5 11) :=
  closeBlock _ (.show3 0x80800040002000844404808010200400046800210 0x80800040002000844404808010200400046800210 0x80800040002000844404808010200400046800210) rfl (by decide +kernel)
theorem rb4c1c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c1d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c1e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c1f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) 5 15) :=
  closeBlock _ (.show3 0x80800040002000010c080c0c10020400040000210 0x80800040002000010c080c0c10020400040000210 0x4008000010000020000000080080000100000220300400c01800001004002000002d1) rfl (by decide +kernel)
theorem rb4c1 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 1) :=
  cases16 _ 5 (by decide) rb4c10 rb4c11 rb4c12 rb4c13 rb4c14 rb4c15 rb4c16 rb4c17 rb4c18 rb4c19 rb4c1a rb4c1b rb4c1c rb4c1d rb4c1e rb4c1f
theorem rb4c2 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c3 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 3) :=
  closeBlock _ (.show3 0x80800040002000050101000410020400040000210 0x40080000100000200000000800800001000002a0040880000800001004002000002d1 0x40080000100000200000000800800001000002a0040080000800001004002000002d1) rfl (by decide +kernel)
theorem rb4c4 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c5 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c6 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c7 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c8 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c9 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4ca : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4cb : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4cc : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4cd : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4ce : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4cf : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4c : dead (revise (revise (revise (seed 4) 0 11) 4 4) 3 12) :=
  cases16 _ 6 (by decide) rb4c0 rb4c1 rb4c2 rb4c3 rb4c4 rb4c5 rb4c6 rb4c7 rb4c8 rb4c9 rb4ca rb4cb rb4cc rb4cd rb4ce rb4cf
theorem rb4d0 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d10 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d11 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d12 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) 5 2) :=
  closeBlock _ (.show3 0x40080000100000200000000800800001000000408c008a30b00000c004002000002d1 0x80800040002000020301030810080400040000210 0x80800040002000020301030810080400040000210) rfl (by decide +kernel)
theorem rb4d13 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) 5 3) :=
  closeBlock _ (.show3 0x80800040002000a0a101a14810080400046800210 0x80800040002000a0a101a14810080400046800210 0x80800040002000a0a101a14810080400046800210) rfl (by decide +kernel)
theorem rb4d14 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d15 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d16 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d17 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d18 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d19 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d1a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d1b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) 5 11) :=
  closeBlock _ (.show3 0x80800040002000a4c40480c410020400046800210 0x80800040002000a4c40480c410020400046800210 0x80800040002000a4c40480c410020400046800210) rfl (by decide +kernel)
theorem rb4d1c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d1d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d1e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d1f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) 5 15) :=
  closeBlock _ (.fork 515858 (.show3 0x8080004000200001c80884e110e00400046800210 0x4008000010000020000000080080000100000020600c0840c200020004002000002d1 0x8080004000200001c80884e110e00400046800210) (.show3 0x4008000010000020000000080080000100000021ec040840e600009004002000002d1 0x80800040002000010b08140310020400040000210 0x4008000010000020000000080080000100000221ec040840e600001004002000002d1)) rfl (by decide +kernel)
theorem rb4d1 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 1) :=
  cases16 _ 5 (by decide) rb4d10 rb4d11 rb4d12 rb4d13 rb4d14 rb4d15 rb4d16 rb4d17 rb4d18 rb4d19 rb4d1a rb4d1b rb4d1c rb4d1d rb4d1e rb4d1f
theorem rb4d2 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d30 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d31 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d32 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d33 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) 1 3) :=
  closeBlock _ (.show3 0x2080008a20221028a00010000198 0x2080008a20221028a00010000198 0x2080008a20221028a00010000198) rfl (by decide +kernel)
theorem rb4d34 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d35 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d36 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d37 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d38 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d39 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d3a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d3b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d3c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d3d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) 1 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d3e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d3f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d3 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 3) :=
  cases16 _ 1 (by decide) rb4d30 rb4d31 rb4d32 rb4d33 rb4d34 rb4d35 rb4d36 rb4d37 rb4d38 rb4d39 rb4d3a rb4d3b rb4d3c rb4d3d rb4d3e rb4d3f
theorem rb4d4 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d5 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d6 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d7 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d8 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d9 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4da : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 10) :=
  closeBlock _ (.show3 0x80800040002000140401042110020400040000210 0x4008000010000020000000080080000100000080100880402200001004002000002d1 0x80800040002000140401042110020400040000210) rfl (by decide +kernel)
theorem rb4db0 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4db1 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4db2 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4db3 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4db4 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4db5 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4db6 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4db7 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4db8 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4db9 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4dba : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4dbb : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4dbc : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4dbd : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4dbe : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4dbf : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4db : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 11) :=
  cases16 _ 5 (by decide) rb4db0 rb4db1 rb4db2 rb4db3 rb4db4 rb4db5 rb4db6 rb4db7 rb4db8 rb4db9 rb4dba rb4dbb rb4dbc rb4dbd rb4dbe rb4dbf
theorem rb4dc : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4dd : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4de : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 14) :=
  closeBlock _ (.show3 0x8080004000200044080480c410a40400042800210 0x8080004000200044080480c410a40400042800210 0x8080004000200044080480c410a40400042800210) rfl (by decide +kernel)
theorem rb4df : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4d : dead (revise (revise (revise (seed 4) 0 11) 4 4) 3 13) :=
  cases16 _ 6 (by decide) rb4d0 rb4d1 rb4d2 rb4d3 rb4d4 rb4d5 rb4d6 rb4d7 rb4d8 rb4d9 rb4da rb4db rb4dc rb4dd rb4de rb4df
theorem rb4e : dead (revise (revise (revise (seed 4) 0 11) 4 4) 3 14) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000041a80406a0100003d004002000002d1 0x4008000010000020000000080080000100000041e80c07a0100003d004002000002d1 0x80800040002000020a080a08100a0400040000210) rfl (by decide +kernel)
theorem rb4f0 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 0) :=
  closeBlock _ (.fork 130567 (.show3 0x80800040002000208008800810e80400046800210 0x80800040002000208008800810e80400046800210 0x80800040002000208008800810e80400046800210) (.show3 0x2080084184205004100010000198 0x4008000010000020000000080080000100000042000c0800100003d004002000002d1 0x400800001000002000000008008000010000024200040800100003d004002000002d1)) rfl (by decide +kernel)
theorem rb4f10 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f11 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) 1 1) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000081b80106e0100003f004002000002d1 0x80800040002000040e020e08100e0400040000210 0x4008000010000020000000080080000100000281f80107e0100003f004002000002d1) rfl (by decide +kernel)
theorem rb4f12 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f13 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f14 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f15 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f16 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f17 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f18 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f19 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f1a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f1b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f1c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) 1 12) :=
  closeBlock _ (.show3 0x80800040002000022101210810140400040000210 0x80800040002000022101210810140400040000210 0x80800040002000022101210810140400040000210) rfl (by decide +kernel)
theorem rb4f1d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) 1 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f1e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f1f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f1 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 1) :=
  cases16 _ 1 (by decide) rb4f10 rb4f11 rb4f12 rb4f13 rb4f14 rb4f15 rb4f16 rb4f17 rb4f18 rb4f19 rb4f1a rb4f1b rb4f1c rb4f1d rb4f1e rb4f1f
theorem rb4f2 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f3 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f4 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f5 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f6 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f7 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f8 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f9 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4fa : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4fb : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4fc : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 12) :=
  closeBlock _ (.show3 0x208000480c20d008300010000198 0x208000480c20d008300010000198 0x208000480c20d008300010000198) rfl (by decide +kernel)
theorem rb4fd : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 13) :=
  closeBlock _ (.show3 0x208000480c20d008300010000198 0x208000480c20d008300010000198 0x208000480c20d008300010000198) rfl (by decide +kernel)
theorem rb4fe : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4ff : dead (revise (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb4f : dead (revise (revise (revise (seed 4) 0 11) 4 4) 3 15) :=
  cases16 _ 6 (by decide) rb4f0 rb4f1 rb4f2 rb4f3 rb4f4 rb4f5 rb4f6 rb4f7 rb4f8 rb4f9 rb4fa rb4fb rb4fc rb4fd rb4fe rb4ff
theorem rb4 : dead (revise (revise (seed 4) 0 11) 4 4) :=
  cases16 _ 3 (by decide) rb40 rb41 rb42 rb43 rb44 rb45 rb46 rb47 rb48 rb49 rb4a rb4b rb4c rb4d rb4e rb4f
#print axioms rb4
end SmallRun.Regular
