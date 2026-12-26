import RegularGate
namespace SmallRun.Regular
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
theorem r960 : dead (revise (revise (revise (seed 4) 0 9) 4 6) 3 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r961 : dead (revise (revise (revise (seed 4) 0 9) 4 6) 3 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r962 : dead (revise (revise (revise (seed 4) 0 9) 4 6) 3 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9630 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96310 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96311 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96312 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96313 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96314 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96315 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96316 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) 1 6) :=
  closeBlock _ (.fork 405991 (.show3 0x80800040002000080203020110020300040000210 0x2080092404405010400014000198 0x80800040002000080203020110020300040000210) (.show3 0x80800040002000020803020110020300040000210 0x2080092404405010400014000198 0x80800040002000020803020110020300040000210)) rfl (by decide +kernel)
theorem r96317 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96318 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96319 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9631a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9631b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9631c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) 1 12) :=
  closeBlock _ (.fork 799102 (.show3 0x10004420034c400021004400202108488001040000ea80226b 0x10004022034c400001004400202008c88001040000a080226b 0x800800000400000200000c00020a00002010100c00c00010020c0000201000010001000408822320) (.show3 0x4008000010000020000000080080000100000100083980200200009073002000002d1 0x4008000010000020000000080080000100000100082980200200001023002000002d1 0x4008000010000020000000080080000100000300080180200200001003002000002d1)) rfl (by decide +kernel)
theorem r9631d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) 1 13) :=
  closeBlock _ (.fork 864743 (.show3 0x20800a0806ca5020400012800198 0x4008000010000020000000080080000100000040002880200200000821002000002d1 0x4008000010000020000000080080000100000240003080200200010861002000002d1) (.show3 0x4008000010000020000000080080000100000040203980200200009873002000002d1 0x4008000010000020000000080080000100000040202980200200001823002000002d1 0x80800040002000020803020110030300040000210)) rfl (by decide +kernel)
theorem r9631e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) 1 14) :=
  closeBlock _ (.fork 930137 (.show3 0x80800040002000012809020110080900040000210 0x80800040002000012809020110080900040000210 0x80800040002000012809020110080900040000210) (.show3 0x80800040002000092809020110080900040000210 0x80800040002000092809020110080900040000210 0x80800040002000092809020110080900040000210)) rfl (by decide +kernel)
theorem r9631f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9631 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 1) :=
  cases16 _ 1 (by decide) r96310 r96311 r96312 r96313 r96314 r96315 r96316 r96317 r96318 r96319 r9631a r9631b r9631c r9631d r9631e r9631f
theorem r9632 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 2) :=
  closeBlock _ (.fork 930327 (.show3 0x4008000010000020000000080080000100000300e0008020020000c019002000002d1 0x4008000010000020000000080080000100000101200880200200004029002000002d1 0x2080008182081050400016800198) (.show3 0x4008000010000020000000080080000100000040e8008020020000c019002000002d1 0x80800040002000020a01020110080900040000210 0x80800040002000020a01020110080900040000210)) rfl (by decide +kernel)
theorem r9633 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9634 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9635 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9636 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9637 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9638 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9639 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 9) :=
  closeBlock _ (.fork 211431 (.show3 0x80800040002000080201020110010100040000210 0x80800040002000080201020110010100040000210 0x80800040002000080201020110010100040000210) (.fork 866791 (.show3 0x80800040002000020801020110010100040000210 0x80800040002000020801020110010100040000210 0x80800040002000020801020110010100040000210) (.show3 0x4008000010000020000000080080000100000040203980200200009873002000002d1 0x4008000010000020000000080080000100000040203980200200001863002000002d1 0x80800040002000020803020110030300040000210))) rfl (by decide +kernel)
theorem r963a : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r963b : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r963c : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r963d0 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) 6 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r963d1 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) 6 1) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000040e8318020020000c059002000002d1 0x80800040002000020a03020110080900040000210 0x80800040002000020a03020110080900040000210) rfl (by decide +kernel)
theorem r963d2 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) 6 2) :=
  closeBlock _ (.show3 0x808000400020005101a2020110024100040000210 0x808000400020005101a2020110024100040000210 0x4008000010000020000000080080000100005a20069100200200001241002000002d1) rfl (by decide +kernel)
theorem r963d3 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) 6 3) :=
  closeBlock _ (.show3 0x2080008a21a29028400010000198 0x2080008a21a29028400010000198 0x2080008a21a29028400010000198) rfl (by decide +kernel)
theorem r963d4 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r963d5 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r963d6 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r963d7 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) 6 7) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000220081880200200008871002000002d1 0x4008000010000020000000080080000100000020080880200200000821002000002d1 0x208000aa23a29028400016800198) rfl (by decide +kernel)
theorem r963d8 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r963d9 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) 6 9) :=
  closeBlock _ (.fork 998805 (.show3 0x2080008421429028400010000198 0x2080008421429028400010000198 0x2080008421429028400010000198) (.show3 0x2080008421429028400010000198 0x2080008421429028400010000198 0x2080008421429028400010000198)) rfl (by decide +kernel)
theorem r963da : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r963db : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r963dc : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r963dd : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r963de : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) 6 14) :=
  closeBlock _ (.show3 0x80800040002000020803020110000100040000210 0x80800040002000020803020110000100040000210 0x80800040002000020803020110000100040000210) rfl (by decide +kernel)
theorem r963df : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) 6 15) :=
  closeBlock _ (.show3 0x2080008a21a29028400010000198 0x2080008a21a29028400010000198 0x2080008a21a29028400010000198) rfl (by decide +kernel)
theorem r963d : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 13) :=
  cases16 _ 6 (by decide) r963d0 r963d1 r963d2 r963d3 r963d4 r963d5 r963d6 r963d7 r963d8 r963d9 r963da r963db r963dc r963dd r963de r963df
theorem r963e : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r963f : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r963 : dead (revise (revise (revise (seed 4) 0 9) 4 6) 3 3) :=
  cases16 _ 5 (by decide) r9630 r9631 r9632 r9633 r9634 r9635 r9636 r9637 r9638 r9639 r963a r963b r963c r963d r963e r963f
theorem r964 : dead (revise (revise (revise (seed 4) 0 9) 4 6) 3 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r965 : dead (revise (revise (revise (seed 4) 0 9) 4 6) 3 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r966 : dead (revise (revise (revise (seed 4) 0 9) 4 6) 3 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r967 : dead (revise (revise (revise (seed 4) 0 9) 4 6) 3 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r968 : dead (revise (revise (revise (seed 4) 0 9) 4 6) 3 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r969 : dead (revise (revise (revise (seed 4) 0 9) 4 6) 3 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96a : dead (revise (revise (revise (seed 4) 0 9) 4 6) 3 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96b : dead (revise (revise (revise (seed 4) 0 9) 4 6) 3 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96c : dead (revise (revise (revise (seed 4) 0 9) 4 6) 3 12) :=
  closeBlock _ (.fork 511282 (.show3 0x2080008a20a21028400010000198 0x2080008a20a21028400010000198 0x2080008a20a21028400010000198) (.show3 0x80800040002000010102020010020000040000210 0x80800040002000010102020010020000040000210 0x4008000010000020000000080080000100000220041100208000001040002000002d1)) rfl (by decide +kernel)
theorem r96d0 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d1 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d2 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 2) :=
  closeBlock _ (.fork 253733 (.show3 0x4008000010000020000000080080000100000040043880202200008871002000002d1 0x4008000010000020000000080080000100000040043880200200000861002000002d1 0x4008000010000020000000080080000100000240043080204200000861002000002d1) (.show3 0x4008000010000020000000080080000100000e2004040020e200008871002000002d1 0x4008000010000020000000080080000100000020040c00200200000821002000002d1 0x208000b0a30210a8400016800198)) rfl (by decide +kernel)
theorem r96d30 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d31 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d32 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d33 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) 1 3) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000008004388020e200008871002000002d1 0x20800eba0ba210e8400016800198 0x400800001000002000000008008000010000028004208020c200000861002000002d1) rfl (by decide +kernel)
theorem r96d34 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d35 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d36 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d37 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d38 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d39 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d3a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d3b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d3c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d3d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) 1 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d3e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) 1 14) :=
  closeBlock _ (.fork 971061 (.fork 970807 (.show3 0x80800040002000a00101024810084800040000210 0x80800040002000a00101024810084800040000210 0x80800040002000a00101024810084800040000210) (.show3 0x400800001000002000000008008000010000004004008020300000c018002000002d1 0x80800040002000020101020810080800040000210 0x80800040002000020101020810080800040000210)) (.fork 971063 (.show3 0x80800040002000a001a0024810084800040000210 0x80800040002000a001a0024810084800040000210 0x80800040002000a001a0024810084800040000210) (.show3 0x400800001000002000000008008000010000004004110020300000c058002000002d1 0x80800040002000020102020810080800040000210 0x80800040002000020102020810080800040000210))) rfl (by decide +kernel)
theorem r96d3f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) 1 15) :=
  closeBlock _ (.fork 1040181 (.show3 0x80800040002000a001e802481008e800044800210 0x80800040002000a001e802481008e800044800210 0x80800040002000a001e802481008e800044800210) (.show3 0x80800040002000a0010802481008e800044800210 0x80800040002000a0010802481008e800044800210 0x80800040002000a0010802481008e800044800210)) rfl (by decide +kernel)
theorem r96d3 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 3) :=
  cases16 _ 1 (by decide) r96d30 r96d31 r96d32 r96d33 r96d34 r96d35 r96d36 r96d37 r96d38 r96d39 r96d3a r96d3b r96d3c r96d3d r96d3e r96d3f
theorem r96d4 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d5 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d6 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d7 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d8 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d9 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96da : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96db : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96dc : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96dd : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96de : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96df : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96d : dead (revise (revise (revise (seed 4) 0 9) 4 6) 3 13) :=
  cases16 _ 6 (by decide) r96d0 r96d1 r96d2 r96d3 r96d4 r96d5 r96d6 r96d7 r96d8 r96d9 r96da r96db r96dc r96dd r96de r96df
theorem r96e0 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e1 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 1) :=
  closeBlock _ (.fork 516127 (.show3 0x400080000001000000020000000000080008000000100000000020820000000200100000001001a0020006800d0002001000000900008020000023e1 0x40000800000000100000000020000000000000080000800000000100000000000200020000000002000100000000010000000020000020000000002000100000001000230800020102c02858000020001000000001000008200002c24f1 0x80080000040000020000000100810000200810000281a01041ac1a0020080000202080044c802320) (.show3 0x808000400020000848d802081002a800040800210 0x808000400020000848d802081002a800040800210 0x808000400020000848d802081002a800040800210)) rfl (by decide +kernel)
theorem r96e2 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e30 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) 5 0) :=
  closeBlock _ (.fork 909367 (.fork 254007 (.show3 0x1000080000000100000000200000000400000000800000001000000000000100004000000000100006000000020004000014410aa0800100004008200002000400002a240000808000002463 0x1000080000000100000000200000000400000000800000001000000000000100004000000000100006000000020004000014010aa080010000400a200002000400002a040000808000002463 0x10008000001000000200000000020008000001000000200000040000009000640200200400033f5dfa00804800352) (.show3 0x2008000000401004008010000404800010060010000004400010a0022a8 0x2008000000401004008010000404800010060010000004400010a0022a8 0x100080000010000002000000000200080000010000002000000400000090007ff60020040000003dfb00804800352)) (.fork 974901 (.show3 0x400800001000002000000008008000010000004004008020100000c018002000002d1 0x80800040002000020101020810080800040000210 0x80800040002000020101020810080800040000210) (.fork 974903 (.show3 0x80800040002000200101020810080800040000210 0x80800040002000200101020810080800040000210 0x80800040002000200101020810080800040000210) (.show3 0x400800001000002000000008008000010000004004008020100000c018002000002d1 0x80800040002000020101020810080800040000210 0x80800040002000020101020810080800040000210)))) rfl (by decide +kernel)
theorem r96e31 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) 5 1) :=
  closeBlock _ (.fork 516407 (.fork 319799 (.fork 188727 (.fork 123191 (.show3 0x4000800000010000000200000000000800080000001000000000400049140002001000000140028004000420140002001000004882428020000023e1 0x4000800000010000000200000000000800080000001000000000400049140002001000001140228004000422940002001000004082428020000023e1 0x100080000010000002000000000200080000010000002000000400000090007ff60020040003ff7ffb00804800352) (.show3 0x400800001000002000000008008000010000004004350020100003d04a002000002d1 0x4008000010000020000000080080000100000040042d0020100002502a002000002d1 0x8080004000200002010a0208100a0a00040000210)) (.fork 254263 (.show3 0x80800040002000020103020810010900040000210 0x80800040002000020103020810010900040000210 0x80800040002000020103020810010900040000210) (.show3 0x80800040002000020103020810010900040000210 0x80800040002000020103020810010900040000210 0x80800040002000020103020810010900040000210))) (.fork 385335 (.fork 385328 (.show3 0x80800040002000020103020810010900040000210 0x80800040002000020103020810010900040000210 0x80800040002000020103020810010900040000210) (.show3 0x2080004504011008400010000198 0x2080004504011008400010000198 0x2080004504011008400010000198)) (.fork 385343 (.show3 0x2080086506091008400016800198 0x4008000010000020000000080080000100000040042d0020100000102a002000002d1 0x4008000010000020000000080080000100000240043d0020100000907a002000002d1) (.fork 450871 (.show3 0x20800df5060d1008400016800198 0x4008000010000020000000080080000100000100042c00201000004028002000002d1 0x4008000010000020000000080080000100000300043c0020100000c078002000002d1) (.show3 0x8080004000200002010a020810020a00040000210 0x4008000010000020000000080080000100000040042d0020100000102a002000002d1 0x8080004000200002010a020810020a00040000210))))) (.fork 778551 (.fork 647479 (.fork 581943 (.show3 0x8080004000200002010a020810020a00040000210 0x4008000010000020000000080080000100000040042d0020100000102a002000002d1 0x8080004000200002010a020810020a00040000210) (.show3 0x808000400020000201a2020810904800040000210 0x808000400020000201a2020810904800040000210 0x808000400020000201a2020810904800040000210)) (.fork 713015 (.show3 0x400800001000002000000008008000010000004004110020100002c048002000002d1 0x80800040002000020102020810080800040000210 0x80800040002000020102020810080800040000210) (.show3 0x400800001000002000000008008000010000004004110020100000a048002000002d1 0x80800040002000020102020810040800040000210 0x80800040002000020102020810040800040000210))) (.fork 909623 (.fork 844087 (.show3 0x2080084106091000400016800198 0x80800040002000020102020810040800040000210 0x80800040002000020102020810040800040000210) (.show3 0x400800001000002000000008008000010000004004110020100002c048002000002d1 0x808000400020000201a2020810584800040000210 0x808000400020000201a2020810584800040000210)) (.fork 975159 (.show3 0x400800001000002000000008008000010000004004110020100000c048002000002d1 0x80800040002000020102020810080800040000210 0x80800040002000020102020810080800040000210) (.fork 1040695 (.show3 0x400800001000002000000008008000010000004004110020100000c048002000002d1 0x80800040002000020102020810080800040000210 0x80800040002000020102020810080800040000210) (.show3 0x2080084106091000400016800198 0x80800040002000020102020810080800040000210 0x80800040002000020102020810080800040000210)))))) rfl (by decide +kernel)
theorem r96e32 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e33 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) 5 3) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000004004008020100003d07a002000002d1 0x400800001000002000000008008000010000004004088020100002506a002000002d1 0x808000400020000201010208100a0a00040000210) rfl (by decide +kernel)
theorem r96e34 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e35 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e36 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e37 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e38 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e39 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e3a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e3b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e3c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e3d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e3e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e3f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e3 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 3) :=
  cases16 _ 5 (by decide) r96e30 r96e31 r96e32 r96e33 r96e34 r96e35 r96e36 r96e37 r96e38 r96e39 r96e3a r96e3b r96e3c r96e3d r96e3e r96e3f
theorem r96e4 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e5 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e6 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e7 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e8 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e9 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96ea : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96eb : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96ec : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96ed : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96ee : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96ef : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96e : dead (revise (revise (revise (seed 4) 0 9) 4 6) 3 14) :=
  cases16 _ 6 (by decide) r96e0 r96e1 r96e2 r96e3 r96e4 r96e5 r96e6 r96e7 r96e8 r96e9 r96ea r96eb r96ec r96ed r96ee r96ef
theorem r96f0 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 0) :=
  closeBlock _ (.fork 128259 (.show3 0x4008000010000020000000080080000100000023e40080201000038879002000002d1 0x20800d010b48d004400016800198 0x4008000010000020000000080080000100000223e40880201000038879002000002d1) (.fork 128271 (.show3 0x208000c108405004400010000198 0x208000c108405004400010000198 0x208000c108405004400010000198) (.show3 0x80800040002000088028020810884800044800210 0x80800040002000088028020810884800044800210 0x80800040002000088028020810884800044800210))) rfl (by decide +kernel)
theorem r96f10 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f11 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) 1 1) :=
  closeBlock _ (.fork 130071 (.show3 0x4008000010000020000000080080000100000101a0040020100003c008002000002d1 0x20800d010b48d004400016800198 0x4008000010000020000000080080000100000301e00c0020100003c038002000002d1) (.fork 130583 (.show3 0x2080084120405004400010000198 0x2080084120405004400010000198 0x10885040802400008000159) (.show3 0x2080084190405004400010000198 0x4008000010000020000000080080000100000041280c0020100002502a002000002d1 0x80800040002000020a080208100a0a00040000210))) rfl (by decide +kernel)
theorem r96f12 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f13 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) 1 3) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000100e40400201000008808002000002d1 0x20800d010b089088400016800198 0x4008000010000020000000080080000100000301e40c00201000000838002000002d1) rfl (by decide +kernel)
theorem r96f14 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f15 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f16 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f17 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f18 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f19 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f1a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f1b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f1c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) 1 12) :=
  closeBlock _ (.fork 849690 (.show3 0x100080000010000002000000400000080000010000000001000400000027eb00080020040003ffc00c00804800353 0x8080004000200004ec24020810ee6c00044800210 0x8080004000200004ec24020810ee6c00044800210) (.show3 0x100000060910000021004820400000840001040000e080226b 0x1000800000100000020000000002000800000100000020000004000000277f80240020040003ffc02800804800352 0x10000006081000000100482040000004000104000080002269)) rfl (by decide +kernel)
theorem r96f1d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) 1 13) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000100a0040020100002c008002000002d1 0x20800d410b1a9020400016800198 0x4008000010000020000000080080000100000301e00c0020100003c038002000002d1) rfl (by decide +kernel)
theorem r96f1e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f1f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f1 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 1) :=
  cases16 _ 1 (by decide) r96f10 r96f11 r96f12 r96f13 r96f14 r96f15 r96f16 r96f17 r96f18 r96f19 r96f1a r96f1b r96f1c r96f1d r96f1e r96f1f
theorem r96f2 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f30 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) 5 0) :=
  closeBlock _ (.fork 978999 (.show3 0x80800040002000200101020810080800040000210 0x80800040002000200101020810080800040000210 0x80800040002000200101020810080800040000210) (.show3 0x400800001000002000000008008000010000004004008020100000c018002000002d1 0x80800040002000020101020810080800040000210 0x80800040002000020101020810080800040000210)) rfl (by decide +kernel)
theorem r96f31 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) 5 1) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000004004110020100002c048002000002d1 0x808000400020000201a2020810584800040000210 0x808000400020000201a2020810584800040000210) rfl (by decide +kernel)
theorem r96f32 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f33 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f34 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f35 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) 5 5) :=
  closeBlock _ (.show3 0x80800040002000080128020810084800040000210 0x80800040002000080128020810084800040000210 0x80800040002000080128020810084800040000210) rfl (by decide +kernel)
theorem r96f36 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f37 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f38 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f39 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) 5 9) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000004004050020100000c00a002000002d1 0x2080090410011080400010000198 0x8080004000200002010a020810080a00040000210) rfl (by decide +kernel)
theorem r96f3a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f3b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f3c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f3d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) 5 13) :=
  closeBlock _ (.show3 0x80800040002000110122020810024800040000210 0x80800040002000110122020810024800040000210 0x4008000010000020000000080080000100001220049100201000001248002000002d1) rfl (by decide +kernel)
theorem r96f3e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f3f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f3 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 3) :=
  cases16 _ 5 (by decide) r96f30 r96f31 r96f32 r96f33 r96f34 r96f35 r96f36 r96f37 r96f38 r96f39 r96f3a r96f3b r96f3c r96f3d r96f3e r96f3f
theorem r96f4 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f5 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 5) :=
  closeBlock _ (.show3 0x2080024220625004400010000198 0x2080024220625004400010000198 0x2080024220625004400010000198) rfl (by decide +kernel)
theorem r96f6 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f7 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f8 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 8) :=
  closeBlock _ (.fork 520578 (.show3 0x20800d0406485008400016800198 0x4008000010000020000000080080000100000022a42880201000000829002000002d1 0x4008000010000020000000080080000100000223e43880201000008879002000002d1) (.show3 0x4008000010000020000000080080000100000023ec3d8020100000907b002000002d1 0x2080090404405080400010000198 0x4008000010000020000000080080000100000223ec3d8020100000107b002000002d1)) rfl (by decide +kernel)
theorem r96f90 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f91 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) 5 1) :=
  closeBlock _ (.fork 389535 (.show3 0x208000c40540d008400010000198 0x208000c40540d008400010000198 0x208000c40540d008400010000198) (.show3 0x208000c40540d008400010000198 0x208000c40540d008400010000198 0x208000c40540d008400010000198)) rfl (by decide +kernel)
theorem r96f92 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f93 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f94 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f95 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f96 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f97 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f98 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f99 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f9a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f9b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f9c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f9d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f9e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f9f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f9 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 9) :=
  cases16 _ 5 (by decide) r96f90 r96f91 r96f92 r96f93 r96f94 r96f95 r96f96 r96f97 r96f98 r96f99 r96f9a r96f9b r96f9c r96f9d r96f9e r96f9f
theorem r96fa : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96fb : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96fc : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 12) :=
  closeBlock _ (.show3 0x208000c80540d008400010000198 0x208000c80540d008400010000198 0x208000c80540d008400010000198) rfl (by decide +kernel)
theorem r96fd : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96fe : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96ff : dead (revise (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r96f : dead (revise (revise (revise (seed 4) 0 9) 4 6) 3 15) :=
  cases16 _ 6 (by decide) r96f0 r96f1 r96f2 r96f3 r96f4 r96f5 r96f6 r96f7 r96f8 r96f9 r96fa r96fb r96fc r96fd r96fe r96ff
theorem r96 : dead (revise (revise (seed 4) 0 9) 4 6) :=
  cases16 _ 3 (by decide) r960 r961 r962 r963 r964 r965 r966 r967 r968 r969 r96a r96b r96c r96d r96e r96f
#print axioms r96
end SmallRun.Regular
