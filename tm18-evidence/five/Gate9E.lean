import RegularGate
namespace SmallRun.Regular
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
theorem r9e0 : dead (revise (revise (revise (seed 4) 0 9) 4 14) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e1 : dead (revise (revise (revise (seed 4) 0 9) 4 14) 7 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e2 : dead (revise (revise (revise (seed 4) 0 9) 4 14) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e30 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e310 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e311 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e312 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e313 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e314 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) 1 4) :=
  closeBlock _ (.show3 0x80800040002000012909080410080900040000210 0x80800040002000012909080410080900040000210 0x80800040002000012909080410080900040000210) rfl (by decide +kernel)
theorem r9e315 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) 1 5) :=
  closeBlock _ (.fork 389491 (.fork 389427 (.fork 389395 (.fork 389379 (.show3 0x2080014705411008400010000198 0x2080014705411008400010000198 0x2080014705411008400010000198) (.show3 0x208000c105409008400010000198 0x208000c105409008400010000198 0x208000c105409008400010000198)) (.fork 389411 (.show3 0x208000c105409008400010000198 0x208000c105409008400010000198 0x208000c105409008400010000198) (.show3 0x208008f40748d008400016800198 0x4008000010000020000000080080000100000020042880801000000821002000002d1 0x4008000010000020000000080080000100000220043880801000008871002000002d1))) (.fork 389459 (.fork 389443 (.show3 0x208000c305409008400010000198 0x208000c305409008400010000198 0x208000c305409008400010000198) (.show3 0x208000c205409008400010000198 0x208000c205409008400010000198 0x208000c205409008400010000198)) (.fork 389475 (.show3 0x208000c205409008400010000198 0x208000c205409008400010000198 0x208000c205409008400010000198) (.show3 0x208008f007489008400016800198 0x4008000010000020000000080080000100000020082880801000000821002000002d1 0x4008000010000020000000080080000100000220083880801000008871002000002d1)))) (.fork 389555 (.fork 389523 (.fork 389507 (.show3 0x208000e207409008400016800198 0x4008000010000020000000080080000100000020082880801000000821002000002d1 0x4008000010000020000000080080000100000220083880801000008871002000002d1) (.show3 0x208000c40540d008400010000198 0x208000c40540d008400010000198 0x208000c40540d008400010000198)) (.fork 389539 (.show3 0x208000c40540d008400010000198 0x208000c40540d008400010000198 0x208000c40540d008400010000198) (.show3 0x208008f40748d008400016800198 0x4008000010000020000000080080000100000020102880801000000821002000002d1 0x4008000010000020000000080080000100000220103880801000008871002000002d1))) (.fork 389587 (.fork 389571 (.show3 0x208000e307409008400016800198 0x4008000010000020000000080080000100000020102880801000000821002000002d1 0x4008000010000020000000080080000100000220103880801000008871002000002d1) (.show3 0x208000c805c0d008400010000198 0x208000c805c0d008400010000198 0x208000c805c0d008400010000198)) (.fork 389603 (.show3 0x208000c805c0d008400010000198 0x208000c805c0d008400010000198 0x208000c805c0d008400010000198) (.fork 389619 (.show3 0x208008f40748d008400016800198 0x4008000010000020000000080080000100000020202880801000000821002000002d1 0x4008000010000020000000080080000100000220203880801000008871002000002d1) (.show3 0x208000c205409008400010000198 0x208000c205409008400010000198 0x208000c205409008400010000198)))))) rfl (by decide +kernel)
theorem r9e316 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e317 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) 1 7) :=
  closeBlock _ (.fork 467331 (.fork 467267 (.fork 467235 (.fork 467219 (.show3 0x80800040002000011303080110020300040000210 0x40080000100000200000000800800001000000208c2980800200001023002000002d1 0x40080000100000200000000800800001000002234c1180800200001053002000002d1) (.show3 0x80800040002000010303080110020300040000210 0x40080000100000200000000800800001000000210c2980800200001023002000002d1 0x40080000100000200000000800800001000002208c1180800200001053002000002d1)) (.fork 467251 (.show3 0x80800040002000010103080110020300040000210 0x4008000010000020000000080080000100000020042980800200001023002000002d1 0x4008000010000020000000080080000100000220041180800200001053002000002d1) (.show3 0x80800040002000010103080110020300040000210 0x4008000010000020000000080080000100000020042980800200001023002000002d1 0x4008000010000020000000080080000100000220041180800200001053002000002d1))) (.fork 467299 (.fork 467283 (.show3 0x80800040002000010303080110020300040000210 0x40080000100000200000000800800001000000208c2980800200001023002000002d1 0x40080000100000200000000800800001000002214c1180800200001053002000002d1) (.show3 0x80800040002000012203080110020300040000210 0x4008000010000020000000080080000100000020082980800200001023002000002d1 0x4008000010000020000000080080000100000220081180800200001053002000002d1)) (.fork 467315 (.show3 0x80800040002000010203080110020300040000210 0x4008000010000020000000080080000100000020082980800200001023002000002d1 0x4008000010000020000000080080000100000220081180800200001053002000002d1) (.show3 0x80800040002000010203080110020300040000210 0x4008000010000020000000080080000100000020082980800200001023002000002d1 0x4008000010000020000000080080000100000220081180800200001053002000002d1)))) (.fork 467395 (.fork 467363 (.fork 467347 (.show3 0x80800040002000011303080110020300040000210 0x40080000100000200000000800800001000000228c2980800200001023002000002d1 0x40080000100000200000000800800001000002214c1180800200001053002000002d1) (.show3 0x80800040002000010303080110020300040000210 0x40080000100000200000000800800001000000208c2980800200001023002000002d1 0x40080000100000200000000800800001000002214c1180800200001053002000002d1)) (.fork 467379 (.show3 0x80800040002000010403080110020300040000210 0x4008000010000020000000080080000100000020102980800200001023002000002d1 0x4008000010000020000000080080000100000220101180800200001053002000002d1) (.show3 0x80800040002000010403080110020300040000210 0x4008000010000020000000080080000100000020102980800200001023002000002d1 0x4008000010000020000000080080000100000220101180800200001053002000002d1))) (.fork 467427 (.fork 467411 (.show3 0x80800040002000011303080110020300040000210 0x40080000100000200000000800800001000000208c2980800200001023002000002d1 0x40080000100000200000000800800001000002234c1180800200001053002000002d1) (.show3 0x80800040002000010303080110020300040000210 0x40080000100000200000000800800001000000200c2980800200001023002000002d1 0x40080000100000200000000800800001000002218c1180800200001053002000002d1)) (.fork 467443 (.show3 0x80800040002000010803080110020300040000210 0x4008000010000020000000080080000100000020202980800200001023002000002d1 0x4008000010000020000000080080000100000220201180800200001053002000002d1) (.fork 491811 (.show3 0x80800040002000010803080110020300040000210 0x4008000010000020000000080080000100000020202980800200001023002000002d1 0x4008000010000020000000080080000100000220201180800200001053002000002d1) (.show3 0x800800000400000200000010001900008900100020f00010001e200080010000200100046e822320 0x800800000400000200000010001900008900100020f00010001e200080010000200100046e822320 0x800800000400000200000001001f33008f33100002f33010001f33008f33000020f330046e802320)))))) rfl (by decide +kernel)
theorem r9e318 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e319 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e31a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e31b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e31c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e31d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) 1 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e31e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) 1 14) :=
  closeBlock _ (.fork 946515 (.fork 930131 (.fork 921939 (.fork 917875 (.show3 0x10088240828400008000159 0x4008000010000020000000080080000100000021242c8080d200004029002000002d1 0x800800000400000200000001c18010008e00100008018010e00018008e180000080180046e802320) (.show3 0x80800040002000010209080b10080900040000210 0x80800040002000010209080b10080900040000210 0x80800040002000010209080b10080900040000210)) (.fork 926035 (.show3 0x80800040002000012909080910080900040000210 0x80800040002000012909080910080900040000210 0x80800040002000012909080910080900040000210) (.show3 0x80800040002000012809080110080900040000210 0x80800040002000012809080110080900040000210 0x80800040002000012809080110080900040000210))) (.fork 938323 (.fork 934227 (.show3 0x80800040002000012809080110080900040000210 0x80800040002000012809080110080900040000210 0x80800040002000012809080110080900040000210) (.show3 0x80800040002000012009080010080900040000210 0x80800040002000012009080010080900040000210 0x80800040002000012009080010080900040000210)) (.fork 938355 (.show3 0x4008000010000020000000080080000100000020003c8080000000c079002000002d1 0x4008000010000020000000080080000100000020002c80800000004029002000002d1 0x8080004000200001e00908e010080900046800210) (.fork 942419 (.show3 0x8080004000200001020908e010080900040000210 0x4008000010000020000000080080000100000020082c80800000004029002000002d1 0x4008000010000020000000080080000100000220083c80800000004079002000002d1) (.show3 0x80800040002000012209080210080900040000210 0x80800040002000012209080210080900040000210 0x80800040002000012209080210080900040000210))))) (.fork 962899 (.fork 954707 (.fork 950611 (.show3 0x80800040002000012209080210080900040000210 0x80800040002000012209080210080900040000210 0x80800040002000012209080210080900040000210) (.show3 0x10088242028400008000159 0x100080000010000002000000400000080000010000000001000400000008024032008014800001002900800000353 0x80080000040000020000001041801000821810000801801020001800820000000801000400022320)) (.fork 958803 (.show3 0x80800040002000012909080910080900040000210 0x80800040002000012909080910080900040000210 0x80800040002000012909080910080900040000210) (.show3 0x80800040002000012909080410080900040000210 0x80800040002000012909080410080900040000210 0x80800040002000012909080410080900040000210))) (.fork 971091 (.fork 966995 (.show3 0x80800040002000012909080410080900040000210 0x80800040002000012909080410080900040000210 0x80800040002000012909080410080900040000210) (.show3 0x10088244028400008000159 0x100080000010000002000000400000080000010000000001000400000008024032008014800001002900800000353 0x80080000040000020000000141801000801810000801801021801800821800000801800400002320)) (.fork 975187 (.show3 0x4008000010000020000000080080000100000020843c8080b00000c079002000002d1 0x4008000010000020000000080080000100000020042c80801000004029002000002d1 0x4008000010000020000000080080000100000221443c80805000004079002000002d1) (.fork 979283 (.show3 0x80800040002000012109080810080900040000210 0x80800040002000012109080810080900040000210 0x80800040002000012109080810080900040000210) (.show3 0x80800040002000012109080810080900040000210 0x80800040002000012109080810080900040000210 0x80800040002000012109080810080900040000210)))))) rfl (by decide +kernel)
theorem r9e31f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) 1 15) :=
  closeBlock _ (.fork 1003859 (.show3 0x208000c205409008400010000198 0x208000c205409008400010000198 0x8080004000200001800908e010080900046800210) (.show3 0x208000c205409008400010000198 0x208000c205409008400010000198 0x8080004000200001e00908e010080900046800210)) rfl (by decide +kernel)
theorem r9e31 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 1) :=
  cases16 _ 1 (by decide) r9e310 r9e311 r9e312 r9e313 r9e314 r9e315 r9e316 r9e317 r9e318 r9e319 r9e31a r9e31b r9e31c r9e31d r9e31e r9e31f
theorem r9e32 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e33 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e34 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e35 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e36 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e37 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 7) :=
  closeBlock _ (.fork 763667 (.fork 305107 (.show3 0x10000820024000002020400a0000c86400002400008000226b 0x10008000001000000200000000020008000001000000200000040000000fffc0240080020003ffe02500806800352 0x200800000048000440901000044000480800803000000440001000222a8) (.fork 370643 (.show3 0x80800040002000010902080410080500040000210 0x80800040002000010902080410080500040000210 0x80800040002000010902080410080500040000210) (.show3 0x20800a08a28a1008400012800198 0x4008000010000020000000080080000100000021d80900800800009025002000002d1 0x4008000010000020000000080080000100000221980100800800001015002000002d1))) (.fork 960275 (.show3 0x4008000010000020000000080080000100000020d8010080080000a005002000002d1 0x80800040002000010602080410040500040000210 0x80800040002000010602080410040500040000210) (.fork 960467 (.show3 0x80800040002000010b02080410080500040000210 0x80800040002000010b02080410080500040000210 0x80800040002000010b02080410080500040000210) (.show3 0x80800040002000010902080410080500040000210 0x80800040002000010902080410080500040000210 0x80800040002000010902080410080500040000210)))) rfl (by decide +kernel)
theorem r9e380 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) 6 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e381 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) 6 1) :=
  closeBlock _ (.show3 0x1020484a028400008000159 0x2080010110491090400010000198 0x2080010110491090400010000198) rfl (by decide +kernel)
theorem r9e382 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e383 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) 6 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e384 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e385 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e386 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e387 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e388 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e389 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) 6 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e38a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e38b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e38c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e38d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e38e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e38f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) 6 15) :=
  closeBlock _ (.fork 350451 (.fork 334067 (.show3 0x8080004000200001080808e010800100040000210 0x8080004000200001080808e010800100040000210 0x8080004000200001080808e010800100040000210) (.fork 338163 (.show3 0x8080004000200001080808e010e00100040000210 0x2080014711405008400010000198 0x8080004000200001080808e010e00100040000210) (.show3 0x80800040002000010808080110200100040000210 0x4008000010000020000000080080000100000020200c00800200000021002000002d1 0x80800040002000010808080110200100040000210))) (.fork 469235 (.fork 424179 (.show3 0x8080004000200001080808e010e00100040000210 0x2080018611009008400010000198 0x8080004000200001080808e010e00100040000210) (.show3 0x4008000010000020000000080080000100000020200400800400009001002000002d1 0x80800040002000010808080210020100040000210 0x2080010410081080400010000198)) (.fork 481523 (.show3 0x80800040002000010808080110020100040000210 0x80800040002000010808080110020100040000210 0x2080010410081080400010000198) (.show3 0x8080004000200001080808e010020100040000210 0x2080018611009088400010000198 0x2080018611009088400010000198)))) rfl (by decide +kernel)
theorem r9e38 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 8) :=
  cases16 _ 6 (by decide) r9e380 r9e381 r9e382 r9e383 r9e384 r9e385 r9e386 r9e387 r9e388 r9e389 r9e38a r9e38b r9e38c r9e38d r9e38e r9e38f
theorem r9e39 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3a : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3b : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3c : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 12) :=
  closeBlock _ (.fork 470259 (.fork 425203 (.show3 0x8080004000200001088908e010808100040800210 0x8080004000200001088908e010808100040800210 0x8080004000200001088908e010808100040800210) (.show3 0x4008000010000020000000080080000100000020203d80800400009073002000002d1 0x2080020820881080400010000198 0x2080020820881080400010000198)) (.fork 482547 (.show3 0x8080004000200001080b080110020300040000210 0x20800208208a10a0400010000198 0x20800208208a10a0400010000198) (.show3 0x808000400020000108eb08e01002e300040800210 0x2080028a21a09088400010000198 0x2080028a21a09088400010000198))) rfl (by decide +kernel)
theorem r9e3d0 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) 6 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3d1 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) 6 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3d2 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3d3 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) 6 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3d4 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3d5 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3d6 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3d7 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3d8 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3d9 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) 6 9) :=
  closeBlock _ (.show3 0x80800040002000010102080110020100040000210 0x80800040002000010102080110020100040000210 0x20800204204910a0400010000198) rfl (by decide +kernel)
theorem r9e3da : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3db : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3dc : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3dd : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3de : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3df : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3d : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 13) :=
  cases16 _ 6 (by decide) r9e3d0 r9e3d1 r9e3d2 r9e3d3 r9e3d4 r9e3d5 r9e3d6 r9e3d7 r9e3d8 r9e3d9 r9e3da r9e3db r9e3dc r9e3dd r9e3de r9e3df
theorem r9e3e : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3f : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e3 : dead (revise (revise (revise (seed 4) 0 9) 4 14) 7 3) :=
  cases16 _ 5 (by decide) r9e30 r9e31 r9e32 r9e33 r9e34 r9e35 r9e36 r9e37 r9e38 r9e39 r9e3a r9e3b r9e3c r9e3d r9e3e r9e3f
theorem r9e4 : dead (revise (revise (revise (seed 4) 0 9) 4 14) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e5 : dead (revise (revise (revise (seed 4) 0 9) 4 14) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e6 : dead (revise (revise (revise (seed 4) 0 9) 4 14) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e7 : dead (revise (revise (revise (seed 4) 0 9) 4 14) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e80 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e81 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e82 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e830 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e831 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) 5 1) :=
  closeBlock _ (.fork 467256 (.show3 0x808000400020008101e0080410e0c100046800210 0x808000400020008101e0080410e0c100046800210 0x808000400020008101e0080410e0c100046800210) (.fork 479544 (.show3 0x10008000001000000200000000020008000001000000200000040000df98006be60080008000025bf300806800352 0x100080000010000002000000400000080000010000000001000400000118004026008000800000402300800000353 0x4008000010000020000000080080000100000a60041180800200001053002000002d1) (.show3 0x808000400020009101e208e01002f100046800210 0x808000400020009101e208e01002f100046800210 0x2080010305409088400010000198))) rfl (by decide +kernel)
theorem r9e832 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e833 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e834 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e835 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e836 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e837 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) 5 7) :=
  closeBlock _ (.fork 251704 (.show3 0x8080004000200011010208e010e0f100046800210 0x8080004000200011010208e010e0f100046800210 0x8080004000200011010208e010e0f100046800210) (.fork 1038136 (.show3 0x4008000010000020000000080080000100000020040100802200008811002000002d1 0x4008000010000020000000080080000100000020040900800200000821002000002d1 0x4008000010000020000000080080000100000220040100804200000831002000002d1) (.show3 0x400800001000002000000008008000010000002004010080300000c019002000002d1 0x80800040002000110102082810083900040000210 0x80800040002000110102082810083900040000210))) rfl (by decide +kernel)
theorem r9e838 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e839 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e83a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e83b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e83c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e83d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e83e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e83f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e83 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 3) :=
  cases16 _ 5 (by decide) r9e830 r9e831 r9e832 r9e833 r9e834 r9e835 r9e836 r9e837 r9e838 r9e839 r9e83a r9e83b r9e83c r9e83d r9e83e r9e83f
theorem r9e84 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e85 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e86 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e87 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e88 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e89 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e8a : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e8b : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e8c : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e8d : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e8e : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e8f : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9e8 : dead (revise (revise (revise (seed 4) 0 9) 4 14) 7 8) :=
  cases16 _ 6 (by decide) r9e80 r9e81 r9e82 r9e83 r9e84 r9e85 r9e86 r9e87 r9e88 r9e89 r9e8a r9e8b r9e8c r9e8d r9e8e r9e8f
theorem r9e9 : dead (revise (revise (revise (seed 4) 0 9) 4 14) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ea : dead (revise (revise (revise (seed 4) 0 9) 4 14) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb00 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) 5 0) :=
  closeBlock _ (.fork 466955 (.show3 0x4008000010000020000000080080000100000080200400800400009004002000002d1 0x80800040002000041818080210022400040000210 0x4008000010000020000000080080000100000280200400800400001014002000002d1) (.show3 0x80800040002000041818080110022400040000210 0x80800040002000041818080110022400040000210 0x4008000010000020000000080080000100000280200400800200001014002000002d1)) rfl (by decide +kernel)
theorem r9eb01 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb02 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb03 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) 5 3) :=
  closeBlock _ (.show3 0x80800040002000048801084110a0a400046800210 0x80800040002000048801084110a0a400046800210 0x80800040002000048801084110a0a400046800210) rfl (by decide +kernel)
theorem r9eb04 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb05 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb06 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) 5 6) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000080200100800c00009006002000002d1 0x4008000010000020000000080080000100000080200900802c00001036002000002d1 0x4008000010000020000000080080000100000280200100806c00001036002000002d1) rfl (by decide +kernel)
theorem r9eb07 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) 5 7) :=
  closeBlock _ (.show3 0x100080000010000002000000000200080000010000002000000400000024820004008ef30002431de600806800352 0x1000080000000100000000200000000000020000800000001000000002000000004000000000248020000400082020000000000424000204802002400008ce010000240119c420806e802462 0x800800000400000200000004808002008040100100040040808020008e02000808e420046e802320) rfl (by decide +kernel)
theorem r9eb08 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) 5 8) :=
  closeBlock _ (.fork 469003 (.show3 0x4008000010000020000000080080000100000080200400800400009004002000002d1 0x80800040002000041818080210022400040000210 0x2080010110481080400010000198) (.show3 0x80800040002000041818080110022400040000210 0x80800040002000041818080110022400040000210 0x2080010110491090400010000198)) rfl (by decide +kernel)
theorem r9eb09 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb0a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb0b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb0c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb0d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb0e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb0f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb0 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 0) :=
  cases16 _ 5 (by decide) r9eb00 r9eb01 r9eb02 r9eb03 r9eb04 r9eb05 r9eb06 r9eb07 r9eb08 r9eb09 r9eb0a r9eb0b r9eb0c r9eb0d r9eb0e r9eb0f
theorem r9eb10 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb11 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) 5 1) :=
  closeBlock _ (.show3 0x80800040002000040101080110020600040000210 0x4008000010000020000000080080000100000081442880800200001026002000002d1 0x80800040002000040101080110020600040000210) rfl (by decide +kernel)
theorem r9eb12 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb13 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) 5 3) :=
  closeBlock _ (.show3 0x80800040002000044101084110a0a400046800210 0x80800040002000044101084110a0a400046800210 0x80800040002000044101084110a0a400046800210) rfl (by decide +kernel)
theorem r9eb14 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb15 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb16 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) 5 6) :=
  closeBlock _ (.show3 0x208008c107421008400016800198 0x4008000010000020000000080080000100000081c8090080e400039076002000002d1 0x400800001000002000000008008000010000028188010080c400031076002000002d1) rfl (by decide +kernel)
theorem r9eb17 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) 5 7) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000008188010080c400039066002000002d1 0x4008000010000020000000080080000100000081c8090080e400039076002000002d1 0x400800001000002000000008008000010000028188010080c400031076002000002d1) rfl (by decide +kernel)
theorem r9eb18 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb19 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb1a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb1b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb1c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb1d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb1e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb1f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb1 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 1) :=
  cases16 _ 5 (by decide) r9eb10 r9eb11 r9eb12 r9eb13 r9eb14 r9eb15 r9eb16 r9eb17 r9eb18 r9eb19 r9eb1a r9eb1b r9eb1c r9eb1d r9eb1e r9eb1f
theorem r9eb2 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb30 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) 5 0) :=
  closeBlock _ (.fork 467003 (.fork 421947 (.show3 0x8080004000200004018808e010e00400040000210 0x8080004000200004018808e010e00400040000210 0x4008000010000020000000080080000100000280040400800000000014002000002d1) (.show3 0x4008000010000020000000080080000100000080040400800400009004002000002d1 0x80800040002000040118080210022400040000210 0x80800040002000040118080210022400040000210)) (.fork 479291 (.show3 0x80800040002000040118080110022400040000210 0x80800040002000040118080110022400040000210 0x80800040002000040118080110022400040000210) (.show3 0x8080004000200004011808e010022400040000210 0x8080004000200004011808e010022400040000210 0x4008000010000020000000080080000100000280040400800000001014002000002d1))) rfl (by decide +kernel)
theorem r9eb31 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) 5 1) :=
  closeBlock _ (.fork 467259 (.fork 459067 (.show3 0x4008000010000020000000080080000100000080041100800400009046002000002d1 0x4008000010000020000000080080000100000080042900800400001026002000002d1 0x4008000010000020000000080080000100000280041100800400001056002000002d1) (.show3 0x100080000010000002000000400000080000010000000001000400000020004050008004000002400400800000353 0x4008000010000020000000080080000100000080042c00801000001024002000002d1 0x1000800000100000020000004000000800000100000000010004000000a0004050008004000000401400800000353)) (.fork 479547 (.show3 0x80800040002000040101080110020600040000210 0x4008000010000020000000080080000100000080042880800200001026002000002d1 0x80800040002000040101080110020600040000210) (.show3 0x808000400020000401e008e01002c400046800210 0x808000400020000401e008e01002c400046800210 0x808000400020000401e008e01002c400046800210))) rfl (by decide +kernel)
theorem r9eb32 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb33 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) 5 3) :=
  closeBlock _ (.show3 0x80800040002000040101084110a0a400046800210 0x80800040002000040101084110a0a400046800210 0x80800040002000040101084110a0a400046800210) rfl (by decide +kernel)
theorem r9eb34 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb35 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb36 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb37 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb38 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb39 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb3a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb3b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb3c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb3d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb3e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb3f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb3 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 3) :=
  cases16 _ 5 (by decide) r9eb30 r9eb31 r9eb32 r9eb33 r9eb34 r9eb35 r9eb36 r9eb37 r9eb38 r9eb39 r9eb3a r9eb3b r9eb3c r9eb3d r9eb3e r9eb3f
theorem r9eb4 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb5 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb6 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb7 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb8 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb9 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eba : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebb : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebc : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebd0 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebd1 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebd2 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebd3 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebd4 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebd5 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) 5 5) :=
  closeBlock _ (.fork 460251 (.show3 0x4008000010000020000000080080000100000080100200801800008804002000002d1 0x208008c80bc0500c400012800198 0x200800000040800840005000040400c80080c80040008840001000022a8) (.show3 0x4008000010000020000000080080000100000080100200801000009004002000002d1 0x208008c80bc05080400012800198 0x4008000010000020000000080080000100000281d00a00801000001034002000002d1)) rfl (by decide +kernel)
theorem r9ebd6 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebd7 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) 5 7) :=
  closeBlock _ (.fork 567259 (.fork 305115 (.fork 174043 (.fork 108507 (.show3 0x20800008808a1004400010000198 0x808000400020000406020804101e0400040000210 0x20800008808a1004400010000198) (.show3 0x20800008808a1004400010000198 0x80800040002000040602080410060400040000210 0x20800008808a1004400010000198)) (.fork 239579 (.show3 0x80800040002000040602080410010400040000210 0x80800040002000040602080410010400040000210 0x20800008808a1020400010000198) (.show3 0x80800040002000040602080410010400040000210 0x80800040002000040602080410010400040000210 0x20800008808a1080400010000198))) (.fork 436187 (.fork 370651 (.show3 0x80800040002000040602080410080400040000210 0x80800040002000040602080410080400040000210 0x20800008808a1008400010000198) (.show3 0x80800040002000040602080410220400040000210 0x80800040002000040602080410220400040000210 0x20800008808a1008400010000198)) (.fork 501723 (.show3 0x80800040002000040602080410020400040000210 0x80800040002000040602080410020400040000210 0x20800008808a10a0400010000198) (.show3 0x80800040002000040602080410020400040000210 0x80800040002000040602080410020400040000210 0x20800008808a1080400010000198)))) (.fork 763867 (.fork 657371 (.fork 632795 (.show3 0x20800008808a1010400010000198 0x80800040002000040602080410160400040000210 0x20800008808a1010400010000198) (.show3 0x20800008808a1010400010000198 0x80800040002000040602080410040400040000210 0x20800008808a1010400010000198)) (.fork 698331 (.show3 0x4008000010000020000000080080000100000080380100801c0000a00e002000002d1 0x10023080830400008000159 0x20800008a08050a0400010000198) (.show3 0x400800001000002000000008008000010000008018010080080000a004002000002d1 0x80800040002000040602080410040400040000210 0x20800008808a10a0400010000198))) (.fork 894939 (.fork 829403 (.show3 0x20800008808a1000400010000198 0x80800040002000040602080410040400040000210 0x20800008808a1000400010000198) (.show3 0x80800040002000040602080410180400040000210 0x80800040002000040602080410180400040000210 0x20800008808a1020400010000198)) (.fork 960475 (.show3 0x20800008808a1020400010000198 0x80800040002000040602080410060400040000210 0x20800008808a1020400010000198) (.fork 1026011 (.show3 0x80800040002000040602080410080400040000210 0x80800040002000040602080410080400040000210 0x20800008808a1020400010000198) (.show3 0x80800040002000040602080410080400040000210 0x80800040002000040602080410080400040000210 0x20800008808a1000400010000198)))))) rfl (by decide +kernel)
theorem r9ebd8 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebd9 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebda : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) 5 10) :=
  closeBlock _ (.fork 469723 (.show3 0x4008000010000020000000080080000100000080100200800400009004002000002d1 0x80800040002000040404080210020400040000210 0x80800040002000040404080210020400040000210) (.show3 0x80800040002000040404080110020400040000210 0x80800040002000040404080110020400040000210 0x80800040002000040404080110020400040000210)) rfl (by decide +kernel)
theorem r9ebdb : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebdc : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebdd : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebde : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebdf : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebd : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 13) :=
  cases16 _ 5 (by decide) r9ebd0 r9ebd1 r9ebd2 r9ebd3 r9ebd4 r9ebd5 r9ebd6 r9ebd7 r9ebd8 r9ebd9 r9ebda r9ebdb r9ebdc r9ebdd r9ebde r9ebdf
theorem r9ebe : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ebf : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eb : dead (revise (revise (revise (seed 4) 0 9) 4 14) 7 11) :=
  cases16 _ 6 (by decide) r9eb0 r9eb1 r9eb2 r9eb3 r9eb4 r9eb5 r9eb6 r9eb7 r9eb8 r9eb9 r9eba r9ebb r9ebc r9ebd r9ebe r9ebf
theorem r9ec : dead (revise (revise (revise (seed 4) 0 9) 4 14) 7 12) :=
  closeBlock _ (.show3 0x80800040002000010102080110020100040000210 0x80800040002000010102080110020100040000210 0x20800208208a10a0400010000198) rfl (by decide +kernel)
theorem r9ed0 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed1 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed2 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed30 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed31 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed32 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed33 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed34 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed35 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed36 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed37 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed38 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed39 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed3a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed3b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed3c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed3d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) 1 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed3e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed3f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed3 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 3) :=
  cases16 _ 1 (by decide) r9ed30 r9ed31 r9ed32 r9ed33 r9ed34 r9ed35 r9ed36 r9ed37 r9ed38 r9ed39 r9ed3a r9ed3b r9ed3c r9ed3d r9ed3e r9ed3f
theorem r9ed4 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed5 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed6 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed7 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed8 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed9 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eda : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9edb : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9edc : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9edd : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ede : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9edf : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ed : dead (revise (revise (revise (seed 4) 0 9) 4 14) 7 13) :=
  cases16 _ 6 (by decide) r9ed0 r9ed1 r9ed2 r9ed3 r9ed4 r9ed5 r9ed6 r9ed7 r9ed8 r9ed9 r9eda r9edb r9edc r9edd r9ede r9edf
theorem r9ee : dead (revise (revise (revise (seed 4) 0 9) 4 14) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef0 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 0) :=
  closeBlock _ (.fork 95759 (.fork 87311 (.fork 75023 (.fork 70927 (.show3 0x80800040002000088020088010884800046800210 0x80800040002000088020088010884800046800210 0x80800040002000088020088010884800046800210) (.show3 0x80800040002000088028088810884800046800210 0x80800040002000088028088810884800046800210 0x80800040002000088028088810884800046800210)) (.fork 79119 (.show3 0x808000400020000880a8080110884800046800210 0x808000400020000880a8080110884800046800210 0x808000400020000880a8080110884800046800210) (.fork 83215 (.show3 0x808000400020000880a8080110884800046800210 0x808000400020000880a8080110884800046800210 0x808000400020000880a8080110884800046800210) (.show3 0x80800040002000088020080010884800046800210 0x80800040002000088020080010884800046800210 0x80800040002000088020080010884800046800210)))) (.fork 91407 (.fork 87567 (.show3 0x808000400020000880e008e01088c800046800210 0x808000400020000880e008e01088c800046800210 0x808000400020000880e008e01088c800046800210) (.fork 87823 (.show3 0x8080004000200008800208e010c8e800046800210 0x8080004000200008800208e010c8e800046800210 0x8080004000200008800208e010c8e800046800210) (.show3 0x8080004000200008800208e010c8e800046800210 0x8080004000200008800208e010c8e800046800210 0x8080004000200008800208e010c8e800046800210))) (.fork 95247 (.show3 0x2080004108401004400010000198 0x2080004108401004400010000198 0x2080004108401004400010000198) (.fork 95503 (.show3 0x80800040002000088010080210c82800046800210 0x80800040002000088010080210c82800046800210 0x80800040002000088010080210c82800046800210) (.show3 0x2080004108481004400010000198 0x2080004108481004400010000198 0x2080004108481004400010000198))))) (.fork 108303 (.fork 100111 (.fork 99599 (.show3 0x2080004180481004400010000198 0x400800001000002000000008008000010000010200090080040002502a002000002d1 0x2080004180481004400010000198) (.show3 0x80800040002000088020088010884800046800210 0x80800040002000088020088010884800046800210 0x80800040002000088020088010884800046800210)) (.fork 103695 (.show3 0x80800040002000088002089010e89800046800210 0x80800040002000088002089010e89800046800210 0x80800040002000088002089010e89800046800210) (.fork 107791 (.show3 0x808000400020000880a8084810884800046800210 0x808000400020000880a8084810884800046800210 0x808000400020000880a8084810884800046800210) (.show3 0x80800040002000088020080410884800046800210 0x80800040002000088020080410884800046800210 0x80800040002000088020080410884800046800210)))) (.fork 120079 (.fork 111887 (.show3 0x2080004180491004400010000198 0x808000400020000818020804100e0c00040000210 0x2080004180491004400010000198) (.fork 115983 (.show3 0x80800040002000088020080410884800046800210 0x80800040002000088020080410884800046800210 0x80800040002000088020080410884800046800210) (.show3 0x80800040002000088020088010884800046800210 0x80800040002000088020088010884800046800210 0x80800040002000088020088010884800046800210))) (.fork 124175 (.show3 0x80800040002000088028080810884800046800210 0x80800040002000088028080810884800046800210 0x80800040002000088028080810884800046800210) (.fork 128271 (.show3 0x80800040002000088028080810884800046800210 0x80800040002000088028080810884800046800210 0x80800040002000088028080810884800046800210) (.show3 0x80800040002000088028080810884800046800210 0x80800040002000088028080810884800046800210 0x80800040002000088028080810884800046800210)))))) rfl (by decide +kernel)
theorem r9ef10 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef11 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) 1 1) :=
  closeBlock _ (.fork 95775 (.fork 95263 (.show3 0x2080004140409004400010000198 0x8080004000200008c80208e010c8e800046800210 0x2080004140409004400010000198) (.show3 0x2080004108481004400010000198 0x8080004000200008c810080210c82800046800210 0x2080004108481004400010000198)) (.fork 100127 (.show3 0x2080004180481004400010000198 0x400800001000002000000008008000010000010128090080040002502a002000002d1 0x80800040002000080a020802100a0a00040000210) (.fork 108319 (.show3 0x2080004180411004400010000198 0x4008000010000020000000080080000100000101200900809000024068002000002d1 0x2080004180411004400010000198) (.show3 0x2080004180491004400010000198 0x80800040002000080e020804100e0c00040000210 0x80800040002000080e020804100e0c00040000210)))) rfl (by decide +kernel)
theorem r9ef12 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef13 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef14 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef15 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef16 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) 1 6) :=
  closeBlock _ (.fork 427807 (.show3 0x1000800000100000020000000002000800000100000020000004000000404a0090008094000002408800800000352 0x20800d810b4110d0400016800198 0x200800000901008140011001004010010080400100000040001000222a8) (.show3 0x4008000010000020000000080080000100000101a0010080d000009068002000002d1 0x4008000010000020000000080080000100000101200900809000001068002000002d1 0x4008000010000020000000080080000100000301e0010080f000001078002000002d1)) rfl (by decide +kernel)
theorem r9ef17 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) 1 7) :=
  closeBlock _ (.show3 0x808000400020000848d808081002a800040800210 0x808000400020000848d808081002a800040800210 0x808000400020000848d808081002a800040800210) rfl (by decide +kernel)
theorem r9ef18 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) 1 8) :=
  closeBlock _ (.fork 554015 (.show3 0x80080000040000020000008008088000800110088048008088020000800100088008000426022320 0x20800d810b4d1010400016800198 0x80080000040000020000008008088000800110088048008088020000800100088008000426022320) (.fork 566559 (.show3 0x4008000010000020000000080080000100000101a0000080040003c008002000002d1 0x8080004000200008c810080210c82800046800210 0x4008000010000020000000080080000100000301e0000080040003c018002000002d1) (.show3 0x4008000010000020000000080080000100000101a0000080080003c008002000002d1 0x80800040002000088820080410884800046800210 0x4008000010000020000000080080000100000301e0000080080003c018002000002d1))) rfl (by decide +kernel)
theorem r9ef19 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef1a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef1b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef1c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef1d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) 1 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef1e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef1f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef1 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 1) :=
  cases16 _ 1 (by decide) r9ef10 r9ef11 r9ef12 r9ef13 r9ef14 r9ef15 r9ef16 r9ef17 r9ef18 r9ef19 r9ef1a r9ef1b r9ef1c r9ef1d r9ef1e r9ef1f
theorem r9ef2 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef30 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef31 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef32 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef33 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef34 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) 5 4) :=
  closeBlock _ (.show3 0x208000c309405008400010000198 0x208000c309405008400010000198 0x208000c309405008400010000198) rfl (by decide +kernel)
theorem r9ef35 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) 5 5) :=
  closeBlock _ (.fork 660799 (.fork 365887 (.show3 0x208000c309405008400010000198 0x208000c309405008400010000198 0x208000c309405008400010000198) (.fork 562495 (.show3 0x2080018609011008400010000198 0x2080018609011008400010000198 0x2080018609011008400010000198) (.show3 0x808000400020000801a8084810814800040000210 0x2080018209011010400010000198 0x2080018209011010400010000198))) (.fork 759103 (.show3 0x400800001000002000000008008000010000010004240080d00000a008002000002d1 0x20800de20b4050d0400016800198 0x4008000010000020000000080080000100000300043c0080f000002078002000002d1) (.fork 918847 (.show3 0x808000400020000801a8084810044800040000210 0x808000400020000801a8084810044800040000210 0x808000400020000801a8084810044800040000210) (.show3 0x80800040002000080128080110084800040000210 0x80800040002000080128080110084800040000210 0x80800040002000080128080110084800040000210)))) rfl (by decide +kernel)
theorem r9ef36 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) 5 6) :=
  closeBlock _ (.show3 0x208001c511405008400010000198 0x208001c511405008400010000198 0x208001c511405008400010000198) rfl (by decide +kernel)
theorem r9ef37 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) 5 7) :=
  closeBlock _ (.show3 0x208000e38b405008400016800198 0x4008000010000020000000080080000100000100040900809000004068002000002d1 0x400800001000002000000008008000010000030004010080f00003c078002000002d1) rfl (by decide +kernel)
theorem r9ef38 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) 5 8) :=
  closeBlock _ (.fork 337983 (.show3 0x208001c511405008400010000198 0x208001c511405008400010000198 0x208001c511405008400010000198) (.fork 481343 (.show3 0x808000400020000801e908011020e800046800210 0x100080000010000002000000400000080000010000000001000400000040007ff20080008000001fa800806800353 0x1000800000100000020000000002000800000100000020000004000000c0007ff20080008000001df800806800352) (.show3 0x808000400020000801fb08e01002ea00046800210 0x2080018611009088400010000198 0x2080018611009088400010000198))) rfl (by decide +kernel)
theorem r9ef39 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) 5 9) :=
  closeBlock _ (.fork 350527 (.fork 334143 (.show3 0x8080004000200008010808e010800800040000210 0x8080004000200008010808e010800800040000210 0x8080004000200008010808e010800800040000210) (.fork 338239 (.show3 0x208001c511405008400010000198 0x208001c511405008400010000198 0x208001c511405008400010000198) (.show3 0x80800040002000080108080110200800040000210 0x4008000010000020000000080080000100000100043c00800200000068002000002d1 0x4008000010000020000000080080000100000300043c00800200000078002000002d1))) (.fork 424255 (.show3 0x8080004000200008010808e010e00800040000210 0x2080018611009008400010000198 0x2080018611009008400010000198) (.fork 469311 (.show3 0x4008000010000020000000080080000100000100040400800400009008002000002d1 0x80800040002000080108080210020800040000210 0x80800040002000080108080210020800040000210) (.show3 0x80800040002000080108080110020800040000210 0x80800040002000080108080110020800040000210 0x80800040002000080108080110020800040000210)))) rfl (by decide +kernel)
theorem r9ef3a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef3b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef3c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef3d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef3e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef3f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef3 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 3) :=
  cases16 _ 5 (by decide) r9ef30 r9ef31 r9ef32 r9ef33 r9ef34 r9ef35 r9ef36 r9ef37 r9ef38 r9ef39 r9ef3a r9ef3b r9ef3c r9ef3d r9ef3e r9ef3f
theorem r9ef4 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 4) :=
  closeBlock _ (.fork 340303 (.fork 202063 (.show3 0x80800040002000088028088810884800046800210 0x80800040002000088028088810884800046800210 0x80800040002000088028088810884800046800210) (.show3 0x208000c20940500c400010000198 0x208000c20940500c400010000198 0x208000c20940500c400010000198)) (.fork 726351 (.show3 0x80800040002000088848080110208800046800210 0x208000c205405008400010000198 0x208000c205405008400010000198) (.show3 0x808000400020000880e808e81004c800046800210 0x808000400020000880e808e81004c800046800210 0x808000400020000880e808e81004c800046800210))) rfl (by decide +kernel)
theorem r9ef50 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef510 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) 1 0) :=
  closeBlock _ (.show3 0x2080004221405004400010000198 0x2080004221405004400010000198 0x2080004221405004400010000198) rfl (by decide +kernel)
theorem r9ef511 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef512 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef513 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef514 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef515 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) 1 5) :=
  closeBlock _ (.fork 333919 (.fork 332895 (.fork 332383 (.fork 332127 (.show3 0x208000c205405008400010000198 0x208000c205405008400010000198 0x208000c205405008400010000198) (.show3 0x208000c205405008400010000198 0x208000c205405008400010000198 0x208000c205405008400010000198)) (.fork 332639 (.show3 0x208000c251405008400010000198 0x208000c251405008400010000198 0x208000c251405008400010000198) (.show3 0x208000c205405008400010000198 0x208000c205405008400010000198 0x208000c205405008400010000198))) (.fork 333407 (.fork 333151 (.show3 0x208000c209405008400010000198 0x208000c209405008400010000198 0x208000c209405008400010000198) (.show3 0x208000c209405008400010000198 0x208000c209405008400010000198 0x208000c209405008400010000198)) (.fork 333663 (.show3 0x208000c211405008400010000198 0x208000c211405008400010000198 0x208000c211405008400010000198) (.show3 0x208000c289405008400010000198 0x4008000010000020000000080080000100000100200900809000004068002000002d1 0x208000c289405008400010000198)))) (.fork 334943 (.fork 334431 (.fork 334175 (.show3 0x208000c211405008400010000198 0x208000c211405008400010000198 0x208000c211405008400010000198) (.show3 0x208000c211405008400010000198 0x208000c211405008400010000198 0x208000c211405008400010000198)) (.fork 334687 (.show3 0x208000c251405008400010000198 0x208000c251405008400010000198 0x208000c251405008400010000198) (.show3 0x208000c281405008400010000198 0x4008000010000020000000080080000100000101f00a0080f80003e03c002000002d1 0x208000c281405008400010000198))) (.fork 335455 (.fork 335199 (.show3 0x208000c221405008400010000198 0x208000c221405008400010000198 0x208000c221405008400010000198) (.show3 0x208000c221405008400010000198 0x208000c221405008400010000198 0x208000c221405008400010000198)) (.fork 335711 (.show3 0x208000c251405008400010000198 0x208000c251405008400010000198 0x208000c251405008400010000198) (.show3 0x208000c20d405008400010000198 0x208000c20d405008400010000198 0x208000c20d405008400010000198))))) rfl (by decide +kernel)
theorem r9ef516 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) 1 6) :=
  closeBlock _ (.show3 0x80800040002000082828088810024800040000210 0x80800040002000082828088810024800040000210 0x80800040002000082828088810024800040000210) rfl (by decide +kernel)
theorem r9ef517 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef518 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) 1 8) :=
  closeBlock _ (.fork 530783 (.fork 528735 (.show3 0x2080014205405010400010000198 0x2080014205405010400010000198 0x2080014205405010400010000198) (.fork 530527 (.show3 0x2080014205405010400010000198 0x2080014205405010400010000198 0x2080014205405010400010000198) (.show3 0x2080014211405010400010000198 0x2080014211405010400010000198 0x2080014211405010400010000198))) (.fork 531295 (.fork 531039 (.show3 0x2080014211405010400010000198 0x2080014211405010400010000198 0x2080014211405010400010000198) (.show3 0x400800001000002000000008008000010000010130020080580002e00c002000002d1 0x4008000010000020000000080080000100000101f00a0080f80003e03c002000002d1 0x4008000010000020000000080080000100000301f0020080f80003e01c002000002d1)) (.fork 532319 (.show3 0x400800001000002000000008008000010000010130020080580002e00c002000002d1 0x4008000010000020000000080080000100000101f00a0080f80003e03c002000002d1 0x4008000010000020000000080080000100000301f0020080f80003e01c002000002d1) (.show3 0x2080014215405010400010000198 0x2080014215405010400010000198 0x2080014215405010400010000198)))) rfl (by decide +kernel)
theorem r9ef519 : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef51a : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) 1 10) :=
  closeBlock _ (.fork 661599 (.show3 0x4008000010000020000000080080000100000101a8010080d40000a06a002000002d1 0x4008000010000020000000080080000100000101e8090080f40000207a002000002d1 0x80800040002000082a02080a10040a00040000210) (.fork 662879 (.show3 0x100080000010000002000000400000080000010000000001000400000040020010008014000002800800800000353 0x800800000400000200000008c80800008e00100004c00080e00e00008e080000040800046e802320 0x800800000400000200000008c80800008e00100004c00080e00e00008e080000040800046e802320) (.show3 0x400800001000002000000008008000010000010120040080500000a008002000002d1 0x20800fc2236050d8400012800198 0x4008000010000020000000080080000100000301e03c0080f000002078002000002d1))) rfl (by decide +kernel)
theorem r9ef51b : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef51c : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef51d : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) 1 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef51e : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef51f : dead (revise (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef51 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 1) :=
  cases16 _ 1 (by decide) r9ef510 r9ef511 r9ef512 r9ef513 r9ef514 r9ef515 r9ef516 r9ef517 r9ef518 r9ef519 r9ef51a r9ef51b r9ef51c r9ef51d r9ef51e r9ef51f
theorem r9ef52 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 2) :=
  closeBlock _ (.show3 0x10000800000001000000002000000004000000008000000010000000000001000040000000004004200210000800008000005000280004000420021000080000800000210028008000002463 0x100080000010000002000000400000080000010000000001000400000040020030008000800001002800800000353 0x4000800000010000000200000000000800080000001000000001008201040008000200002c00580030008201040008000200001040580020000023e1) rfl (by decide +kernel)
theorem r9ef53 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef54 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef55 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef56 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef57 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef58 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef59 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 9) :=
  closeBlock _ (.fork 954463 (.show3 0x4008000010000020000000080080000100000100200400801000009008002000002d1 0x4008000010000020000000080080000100000101202c00805000001028002000002d1 0x1000800000100000020000000002000800000100000020000004000000c27e37f0008afc00000055f800800800352) (.show3 0x400800001000002000000008008000010000010020040080100000c008002000002d1 0x4008000010000020000000080080000100000101202c00805000004028002000002d1 0x1000800000100000020000000002000800000100000020000004000000c27e37f0008afc00000115f800800800352)) rfl (by decide +kernel)
theorem r9ef5a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef5b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef5c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef5d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef5e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef5f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) 3 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef5 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 5) :=
  cases16 _ 3 (by decide) r9ef50 r9ef51 r9ef52 r9ef53 r9ef54 r9ef55 r9ef56 r9ef57 r9ef58 r9ef59 r9ef5a r9ef5b r9ef5c r9ef5d r9ef5e r9ef5f
theorem r9ef6 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef7 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef8 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 8) :=
  closeBlock _ (.fork 467343 (.show3 0x208000c405405008400010000198 0x208000c405405008400010000198 0x208000c405405008400010000198) (.show3 0x80800040002000080a09080110020a00040000210 0x4008000010000020000000080080000100000102a82c8080020000102a002000002d1 0x80800040002000080a09080110020a00040000210)) rfl (by decide +kernel)
theorem r9ef90 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef91 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) 5 1) :=
  closeBlock _ (.fork 364959 (.fork 352671 (.fork 332191 (.show3 0x208000c405405008400010000198 0x208000c405405008400010000198 0x208000c405405008400010000198) (.show3 0x208000c405405008400010000198 0x208000c405405008400010000198 0x208000c405405008400010000198)) (.fork 356767 (.show3 0x208000c405401008400010000198 0x208000c405401008400010000198 0x208000c405401008400010000198) (.fork 360863 (.show3 0x208008c407481008400016800198 0x4008000010000020000000080080000100000100a82d0080040000102a002000002d1 0x4008000010000020000000080080000100000301e83d0080040000107a002000002d1) (.show3 0x208001c405411008400010000198 0x208001c405411008400010000198 0x208001c405411008400010000198)))) (.fork 377247 (.fork 369055 (.show3 0x208001c405411008400010000198 0x208001c405411008400010000198 0x208001c405411008400010000198) (.fork 373151 (.show3 0x20800dc4074d1008400016800198 0x4008000010000020000000080080000100000101a03c0080080003c068002000002d1 0x4008000010000020000000080080000100000301e03c0080080003c078002000002d1) (.show3 0x208008c40748d008400016800198 0x4008000010000020000000080080000100000101a03c0080080003c068002000002d1 0x4008000010000020000000080080000100000301e03c0080080003c078002000002d1))) (.fork 381343 (.show3 0x208002c405421008400010000198 0x208002c405421008400010000198 0x208002c405421008400010000198) (.fork 479647 (.show3 0x208002c405421008400010000198 0x208002c405421008400010000198 0x208002c405421008400010000198) (.show3 0x8080004000200008c8e808e01002c800046800210 0x4008000010000020000000080080000100000100a02c00800000001028002000002d1 0x4008000010000020000000080080000100000301e03c00800000001078002000002d1))))) rfl (by decide +kernel)
theorem r9ef92 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef93 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) 5 3) :=
  closeBlock _ (.show3 0x208000c405405008400010000198 0x208000c405405008400010000198 0x208000c405405008400010000198) rfl (by decide +kernel)
theorem r9ef94 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef95 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef96 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef97 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) 5 7) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000101a0010080d00003c068002000002d1 0x4008000010000020000000080080000100000101a00900809000034068002000002d1 0x4008000010000020000000080080000100000301e0010080f00003c078002000002d1) rfl (by decide +kernel)
theorem r9ef98 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) 5 8) :=
  closeBlock _ (.fork 469151 (.show3 0x4008000010000020000000080080000100000100200400800400009008002000002d1 0x80800040002000080808080210020800040000210 0x80800040002000080808080210020800040000210) (.show3 0x80800040002000080808080110020800040000210 0x80800040002000080808080110020800040000210 0x80800040002000080808080110020800040000210)) rfl (by decide +kernel)
theorem r9ef99 : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) 5 9) :=
  closeBlock _ (.fork 469407 (.show3 0x4008000010000020000000080080000100000100200400800400009008002000002d1 0x80800040002000080808080210020800040000210 0x80800040002000080808080210020800040000210) (.show3 0x80800040002000080808080110020800040000210 0x80800040002000080808080110020800040000210 0x80800040002000080808080110020800040000210)) rfl (by decide +kernel)
theorem r9ef9a : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef9b : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef9c : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef9d : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef9e : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef9f : dead (revise (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef9 : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 9) :=
  cases16 _ 5 (by decide) r9ef90 r9ef91 r9ef92 r9ef93 r9ef94 r9ef95 r9ef96 r9ef97 r9ef98 r9ef99 r9ef9a r9ef9b r9ef9c r9ef9d r9ef9e r9ef9f
theorem r9efa : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9efb : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9efc : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9efd : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9efe : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9eff : dead (revise (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem r9ef : dead (revise (revise (revise (seed 4) 0 9) 4 14) 7 15) :=
  cases16 _ 6 (by decide) r9ef0 r9ef1 r9ef2 r9ef3 r9ef4 r9ef5 r9ef6 r9ef7 r9ef8 r9ef9 r9efa r9efb r9efc r9efd r9efe r9eff
theorem r9e : dead (revise (revise (seed 4) 0 9) 4 14) :=
  cases16 _ 7 (by decide) r9e0 r9e1 r9e2 r9e3 r9e4 r9e5 r9e6 r9e7 r9e8 r9e9 r9ea r9eb r9ec r9ed r9ee r9ef
#print axioms r9e
end SmallRun.Regular
