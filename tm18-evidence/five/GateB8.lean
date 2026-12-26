import RegularGate
namespace SmallRun.Regular
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
theorem rb80 : dead (revise (revise (revise (seed 4) 0 11) 4 8) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb810 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb811 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb812 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb813 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb814 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb815 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb816 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb817 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb818 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb819 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb81a : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb81b : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb81c : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb81d : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) 1 13) :=
  closeBlock _ (.fork 860647 (.fork 860542 (.show3 0x4008000010000020000000080080000100000e20083888400200038804002000002d1 0x4008000010000020000000080080000100000020080880400200000804002000002d1 0x208000ab044ad020900014800198) (.show3 0x80800040002000080209160110090400040000210 0x80800040002000080209160110090400040000210 0x80800040002000080209160110090400040000210)) (.fork 893310 (.show3 0x4008000010000020000000080080000100000040201980400200009804002000002d1 0x4008000010000020000000080080000100000040200980400200001804002000002d1 0x80800040002000020803140110030400040000210) (.show3 0x808000400020000802081204100c0400040000210 0x808000400020000802081204100c0400040000210 0x808000400020000802081204100c0400040000210))) rfl (by decide +kernel)
theorem rb81e : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb81f : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb81 : dead (revise (revise (revise (seed 4) 0 11) 4 8) 5 1) :=
  cases16 _ 1 (by decide) rb810 rb811 rb812 rb813 rb814 rb815 rb816 rb817 rb818 rb819 rb81a rb81b rb81c rb81d rb81e rb81f
theorem rb82 : dead (revise (revise (revise (seed 4) 0 11) 4 8) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb83 : dead (revise (revise (revise (seed 4) 0 11) 4 8) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb84 : dead (revise (revise (revise (seed 4) 0 11) 4 8) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb85 : dead (revise (revise (revise (seed 4) 0 11) 4 8) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb86 : dead (revise (revise (revise (seed 4) 0 11) 4 8) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb87 : dead (revise (revise (revise (seed 4) 0 11) 4 8) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb88 : dead (revise (revise (revise (seed 4) 0 11) 4 8) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb89 : dead (revise (revise (revise (seed 4) 0 11) 4 8) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8a : dead (revise (revise (revise (seed 4) 0 11) 4 8) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8b : dead (revise (revise (revise (seed 4) 0 11) 4 8) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8c : dead (revise (revise (revise (seed 4) 0 11) 4 8) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d0 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d10 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d11 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) 7 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d12 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) 7 2) :=
  closeBlock _ (.show3 0x80800040002000010303140110020400040000210 0x4008000010000020000000080080000100000021cc3988400200001004002000002d1 0x40080000100000200000000800800001000002218c3188400200001004002000002d1) rfl (by decide +kernel)
theorem rb8d13 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) 7 3) :=
  closeBlock _ (.show3 0x80800040002000010303140110020400040000210 0x2080000120485080800010000198 0x2080000120485080800010000198) rfl (by decide +kernel)
theorem rb8d14 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d15 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d16 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d17 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) 7 7) :=
  closeBlock _ (.fork 929047 (.show3 0x8080004000200002e4c4800410900400046800210 0x8080004000200002e4c4800410900400046800210 0x8080004000200002e4c4800410900400046800210) (.fork 933143 (.show3 0x4008000010000020000000080080000100000041ec3d8ff0020000c004002000002d1 0x4008000010000020000000080080000100000041ec3d8ff00200004004002000002d1 0x80800040002000020b0b1f0110080400040000210) (.show3 0x4008000010000020000000080080000100000041ec3d8ff0020000c004002000002d1 0x4008000010000020000000080080000100000041ec3d8ff00200004004002000002d1 0x80800040002000020b0b1f0110080400040000210))) rfl (by decide +kernel)
theorem rb8d18 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d19 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d1a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d1b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d1c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d1d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d1e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d1f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) 7 15) :=
  closeBlock _ (.fork 367903 (.show3 0x2080038120411008e00010000198 0x2080038120411008e00010000198 0x2080038120411008e00010000198) (.fork 470303 (.show3 0x2080038120411008e00010000198 0x2080038120411008e00010000198 0x2080038120411008e00010000198) (.show3 0x80800040002000080b0b1f0110020400040000210 0x4008000010000020000000080080000100000101ec3d8ff00200001004002000002d1 0x80800040002000080b0b1f0110020400040000210))) rfl (by decide +kernel)
theorem rb8d1 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 1) :=
  cases16 _ 7 (by decide) rb8d10 rb8d11 rb8d12 rb8d13 rb8d14 rb8d15 rb8d16 rb8d17 rb8d18 rb8d19 rb8d1a rb8d1b rb8d1c rb8d1d rb8d1e rb8d1f
theorem rb8d2 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d30 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d31 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d32 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d33 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d34 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d35 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) 1 5) :=
  closeBlock _ (.show3 0x808000400020008401e080e010e00400046800210 0x808000400020008401e080e010e00400046800210 0x808000400020008401e080e010e00400046800210) rfl (by decide +kernel)
theorem rb8d36 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d37 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d38 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d39 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d3a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d3b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d3c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d3d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) 1 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d3e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d3f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) 1 15) :=
  closeBlock _ (.fork 1031477 (.show3 0x80800040002000e001c885e810080400046800210 0x80800040002000e001c885e810080400046800210 0x80800040002000e001c885e810080400046800210) (.show3 0x2080008a20429028a00010000198 0x2080008a20429028a00010000198 0x2080008a20429028a00010000198)) rfl (by decide +kernel)
theorem rb8d3 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 3) :=
  cases16 _ 1 (by decide) rb8d30 rb8d31 rb8d32 rb8d33 rb8d34 rb8d35 rb8d36 rb8d37 rb8d38 rb8d39 rb8d3a rb8d3b rb8d3c rb8d3d rb8d3e rb8d3f
theorem rb8d4 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d5 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d6 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 6) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000080080080400200009004002000002d1 0x4008000010000020000000080080000100000080080880400200001004002000002d1 0x4008000010000020000000080080000100000280081080400200001004002000002d1) rfl (by decide +kernel)
theorem rb8d7 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 7) :=
  closeBlock _ (.show3 0x208000aa20429010a00014800198 0x80080000040000020000080002040004001010080004020002001004001000040004000400022320 0x208000aa20429010a00014800198) rfl (by decide +kernel)
theorem rb8d8 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d9 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8da : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8db : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8dc : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8dd : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8de : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8df : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8d : dead (revise (revise (revise (seed 4) 0 11) 4 8) 5 13) :=
  cases16 _ 6 (by decide) rb8d0 rb8d1 rb8d2 rb8d3 rb8d4 rb8d5 rb8d6 rb8d7 rb8d8 rb8d9 rb8da rb8db rb8dc rb8dd rb8de rb8df
theorem rb8e : dead (revise (revise (revise (seed 4) 0 11) 4 8) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f0 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f10 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f11 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f12 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f13 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f14 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f15 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f16 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f17 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f18 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f19 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f1a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f1b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f1c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f1d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) 1 13) :=
  closeBlock _ (.fork 900885 (.show3 0x4008000010000020000000080080000100000100a0040280080002c004002000002d1 0x4008000010000020000000080080000100000301e00c0f80080003c004002000002d1 0x20800081fc4fd023f00014800198) (.fork 913175 (.show3 0x2080008128429020a00010000198 0x2080008128429020a00010000198 0x2080008128429020a00010000198) (.show3 0x4008000010000020000000080080000100000040a80402a0100002d004002000002d1 0x4008000010000020000000080080000100000041680c0da01000015004002000002d1 0x80800040002000020a081a08100a0400040000210))) rfl (by decide +kernel)
theorem rb8f1e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f1f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f1 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 1) :=
  cases16 _ 1 (by decide) rb8f10 rb8f11 rb8f12 rb8f13 rb8f14 rb8f15 rb8f16 rb8f17 rb8f18 rb8f19 rb8f1a rb8f1b rb8f1c rb8f1d rb8f1e rb8f1f
theorem rb8f2 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f3 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f4 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f5 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 5) :=
  closeBlock _ (.fork 335711 (.fork 335707 (.show3 0x208000c20c405008300010000198 0x208000c20c405008300010000198 0x208000c20c405008300010000198) (.show3 0x208000c20c405008300010000198 0x208000c20c405008300010000198 0x208000c20c405008300010000198)) (.fork 925523 (.show3 0x208000c20c405008300010000198 0x208000c20c405008300010000198 0x208000c20c405008300010000198) (.show3 0x808000400020000129082d0910080400040000210 0x808000400020000129082d0910080400040000210 0x808000400020000129082d0910080400040000210))) rfl (by decide +kernel)
theorem rb8f6 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f7 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f8 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f9 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 9) :=
  closeBlock _ (.fork 470942 (.show3 0x4008000010000020000000080080000100000100200400800400009004002000002d1 0x80800040002000080808080210020400040000210 0x80800040002000080808080210020400040000210) (.fork 933781 (.show3 0x80800040002000080808080110020400040000210 0x80800040002000080808080110020400040000210 0x80800040002000080808080110020400040000210) (.show3 0x2080008480481052000010800198 0x800800000400000200000008008080008010100008040200e00080e000100000080400046e822320 0x2080008480481052000010800198))) rfl (by decide +kernel)
theorem rb8fa : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8fb : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8fc : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8fd : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 13) :=
  closeBlock _ (.show3 0x208000c80c405008300010000198 0x208000c80c405008300010000198 0x208000c80c405008300010000198) rfl (by decide +kernel)
theorem rb8fe : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8ff : dead (revise (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rb8f : dead (revise (revise (revise (seed 4) 0 11) 4 8) 5 15) :=
  cases16 _ 6 (by decide) rb8f0 rb8f1 rb8f2 rb8f3 rb8f4 rb8f5 rb8f6 rb8f7 rb8f8 rb8f9 rb8fa rb8fb rb8fc rb8fd rb8fe rb8ff
theorem rb8 : dead (revise (revise (seed 4) 0 11) 4 8) :=
  cases16 _ 5 (by decide) rb80 rb81 rb82 rb83 rb84 rb85 rb86 rb87 rb88 rb89 rb8a rb8b rb8c rb8d rb8e rb8f
#print axioms rb8
end SmallRun.Regular
