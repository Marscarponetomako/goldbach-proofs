import RegularGate
namespace SmallRun.Regular
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
theorem rac0 : dead (revise (revise (revise (seed 4) 0 10) 4 12) 6 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac10 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac11 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac12 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac130 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) 1 0) :=
  closeBlock _ (.fork 58135 (.show3 0x80800040002000022101140210140400040000210 0x2080080104881004100010000198 0x4008000010000020000000080080000100000240040080400400002004002000002d1) (.show3 0x80800040002000022101140810140400040000210 0x2080084104885004100010000198 0x80800040002000022101140810140400040000210)) rfl (by decide +kernel)
theorem rac131 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac132 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac133 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac134 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac135 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac136 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) 1 6) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000040cc0080402600009004002000002d1 0x4008000010000020000000080080000100000040cc0880406600001004002000002d1 0x40080000100000200000000800800001000002400c0080400600001004002000002d1) rfl (by decide +kernel)
theorem rac137 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) 1 7) :=
  closeBlock _ (.show3 0x1000080000000100000000200000000000020000800000001000000002000000004000000000010840000320042008000000004000490026704800212004ce0100000024000040806e802462 0x800800000400000200000100010001804010100002004804e12010804e020000200040046e802320 0x1000800000100000020000000002000800000100000020000004000090a778c003204ef1800000400400806800352) rfl (by decide +kernel)
theorem rac138 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac139 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac13a : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac13b : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac13c : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) 1 12) :=
  closeBlock _ (.fork 844567 (.show3 0x80800040002000022101140210140400040000210 0x4008000010000020000000080080000100000040440880400400002004002000002d1 0x4008000010000020000000080080000100000240040080400400002004002000002d1) (.show3 0x80800040002000022101140810140400040000210 0x4008000010000020000000080080000100000040440880401000002004002000002d1 0x80800040002000022101140810140400040000210)) rfl (by decide +kernel)
theorem rac13d : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) 1 13) :=
  closeBlock _ (.fork 901911 (.fork 881430 (.show3 0x8080004000200002c10194e010e00400046800210 0x8080004000200002c10194e010e00400046800210 0x8080004000200002c10194e010e00400046800210) (.show3 0x40080000100000200000000800800001000000408c0080400400029004002000002d1 0x40080000100000200000000800800001000000414c0888400400011004002000002d1 0x40080000100000200000000800800001000002410c0088400400011004002000002d1)) (.fork 910103 (.show3 0x400800001000002000000008008000010000004084008040080002a004002000002d1 0x100080000010000002000000400000080000010000000001000400000010044022004002000004800400800000353 0x100080000010000002000000400000080000010000000001000400000090004002004002000004800400800000353) (.show3 0x40080000100000200000000800800001000000408c008040100002c004002000002d1 0x80800040002000020301140810080400040000210 0x80800040002000020301140810080400040000210))) rfl (by decide +kernel)
theorem rac13e : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac13f : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) 1 15) :=
  closeBlock _ (.show3 0x80800040002000a0a101844810080400046800210 0x80800040002000a0a101844810080400046800210 0x80800040002000a0a101844810080400046800210) rfl (by decide +kernel)
theorem rac13 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 3) :=
  cases16 _ 1 (by decide) rac130 rac131 rac132 rac133 rac134 rac135 rac136 rac137 rac138 rac139 rac13a rac13b rac13c rac13d rac13e rac13f
theorem rac14 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac15 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac16 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac17 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac18 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac19 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac1a : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac1b : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 11) :=
  closeBlock _ (.fork 371485 (.fork 346909 (.fork 334621 (.fork 330525 (.show3 0x80800040002000c42404800210100400046800210 0x80800040002000c42404800210100400046800210 0x80800040002000c42404800210100400046800210) (.show3 0x80800040002000844404808010200400046800210 0x80800040002000844404808010200400046800210 0x80800040002000844404808010200400046800210)) (.fork 338717 (.show3 0x80800040002000844404804410a40400046800210 0x80800040002000844404804410a40400046800210 0x80800040002000844404804410a40400046800210) (.fork 342813 (.show3 0x80800040002000844404800110200400046800210 0x80800040002000844404800110200400046800210 0x80800040002000844404800110200400046800210) (.show3 0x80800040002000844404800110200400046800210 0x80800040002000844404800110200400046800210 0x80800040002000844404800110200400046800210)))) (.fork 359197 (.fork 351005 (.show3 0x80800040002000844404800010200400046800210 0x80800040002000844404800010200400046800210 0x80800040002000844404800010200400046800210) (.fork 355101 (.show3 0x8080004000200084c40480e010e00400046800210 0x8080004000200084c40480e010e00400046800210 0x8080004000200084c40480e010e00400046800210) (.show3 0x2080020120801008100010000198 0x2080020120801008100010000198 0x2080020120801008100010000198))) (.fork 363293 (.show3 0x2080020120881008100010000198 0x2080020120881008100010000198 0x2080020120881008100010000198) (.fork 367389 (.show3 0x80800040002000844404808010200400046800210 0x80800040002000844404808010200400046800210 0x80800040002000844404808010200400046800210) (.show3 0x80800040002000844404800410240400046800210 0x80800040002000844404800410240400046800210 0x80800040002000844404800410240400046800210))))) (.fork 391965 (.fork 379677 (.fork 375581 (.show3 0x80800040002000844404800410240400046800210 0x80800040002000844404800410240400046800210 0x80800040002000844404800410240400046800210) (.show3 0x80800040002000844404800410240400046800210 0x80800040002000844404800410240400046800210 0x80800040002000844404800410240400046800210)) (.fork 383773 (.show3 0x80800040002000844404808010200400046800210 0x80800040002000844404808010200400046800210 0x80800040002000844404808010200400046800210) (.fork 387869 (.show3 0x80800040002000844404808410240400046800210 0x80800040002000844404808410240400046800210 0x80800040002000844404808410240400046800210) (.show3 0x80800040002000844404800810a40400046800210 0x80800040002000844404800810a40400046800210 0x80800040002000844404800810a40400046800210)))) (.fork 461597 (.fork 416541 (.show3 0x80800040002000844404800810a40400046800210 0x80800040002000844404800810a40400046800210 0x80800040002000844404800810a40400046800210) (.fork 424733 (.show3 0x80800040002000c4e40480e010020400046800210 0x80800040002000c4e40480e010020400046800210 0x80800040002000c4e40480e010020400046800210) (.show3 0x40080000100000200000000800800001000008c0980208000400009004002000002d1 0x2080020120881080100010000198 0x2080020120881080100010000198))) (.fork 469789 (.show3 0x80800040002000e49404809010020400046800210 0x80800040002000e49404809010020400046800210 0x80800040002000e49404809010020400046800210) (.fork 482077 (.show3 0x80800040002000070504140110020400040000210 0x2080020120885080100010000198 0x2080020120885080100010000198) (.show3 0x80800040002000c4e40480e010020400046800210 0x80800040002000c4e40480e010020400046800210 0x80800040002000c4e40480e010020400046800210)))))) rfl (by decide +kernel)
theorem rac1c : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac1d : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac1e : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac1f : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) 5 15) :=
  closeBlock _ (.fork 913175 (.show3 0x2080008128809021100010000198 0x2080008128809021100010000198 0x2080008128809021100010000198) (.show3 0x4008000010000020000000080080000100000040a80402a0100002d004002000002d1 0x4008000010000020000000080080000100000041680c0da01000015004002000002d1 0x80800040002000020a081a08100a0400040000210)) rfl (by decide +kernel)
theorem rac1 : dead (revise (revise (revise (seed 4) 0 10) 4 12) 6 1) :=
  cases16 _ 5 (by decide) rac10 rac11 rac12 rac13 rac14 rac15 rac16 rac17 rac18 rac19 rac1a rac1b rac1c rac1d rac1e rac1f
theorem rac2 : dead (revise (revise (revise (seed 4) 0 10) 4 12) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac3 : dead (revise (revise (revise (seed 4) 0 10) 4 12) 6 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac4 : dead (revise (revise (revise (seed 4) 0 10) 4 12) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac5 : dead (revise (revise (revise (seed 4) 0 10) 4 12) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac6 : dead (revise (revise (revise (seed 4) 0 10) 4 12) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac7 : dead (revise (revise (revise (seed 4) 0 10) 4 12) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac8 : dead (revise (revise (revise (seed 4) 0 10) 4 12) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac9 : dead (revise (revise (revise (seed 4) 0 10) 4 12) 6 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem raca : dead (revise (revise (revise (seed 4) 0 10) 4 12) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racb0 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racb1 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 1) :=
  closeBlock _ (.fork 470961 (.show3 0x80800040002000010401040110020400040000210 0x4008000010000020000000080080000100000220100880400200001004002000002d1 0x4008000010000020000000080080000100000220100080400200001004002000002d1) (.show3 0x80800040002000090408040110020400040000210 0x80800040002000090408040110020400040000210 0x4008000010000020000000080080000100000320100400400200001004002000002d1)) rfl (by decide +kernel)
theorem racb2 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racb3 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racb4 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racb5 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racb6 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racb7 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racb8 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racb9 : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racba : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racbb : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racbc : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racbd0 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racbd1 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racbd2 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racbd3 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) 5 3) :=
  closeBlock _ (.fork 349117 (.fork 332733 (.show3 0x8080004000200081040184e010800400046800210 0x8080004000200081040184e010800400046800210 0x8080004000200081040184e010800400046800210) (.fork 336829 (.show3 0x80800040002000e10401844110a00400046800210 0x80800040002000e10401844110a00400046800210 0x80800040002000e10401844110a00400046800210) (.show3 0x80800040002000e10401840110200400046800210 0x80800040002000e10401840110200400046800210 0x80800040002000e10401840110200400046800210))) (.fork 467901 (.fork 422845 (.show3 0x80800040002000e1040184e010e00400046800210 0x80800040002000e1040184e010e00400046800210 0x80800040002000e1040184e010e00400046800210) (.show3 0x4008000010000020000000080080000100000e60100088400400009004002000002d1 0x2080020820881080800010000198 0x2080020820881080800010000198)) (.fork 480189 (.show3 0x80800040002000030401140110020400040000210 0x20800208208a10a0800010000198 0x20800208208a10a0800010000198) (.show3 0x80800040002000e3040194e010020400046800210 0x4008000010000020000000080080000100000e60100888400000001004002000002d1 0x2080020aa880908ba00010800198)))) rfl (by decide +kernel)
theorem racbd4 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racbd5 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) 5 5) :=
  closeBlock _ (.fork 275901 (.show3 0x4008000010000020000000080080000100000e20100888400200008804002000002d1 0x20800228088a10a3800016800198 0x4008000010000020000000080080000100000e20100088400200000804002000002d1) (.fork 669117 (.show3 0x80800040002000e40424800110040400046800210 0x80800040002000e40424800110040400046800210 0x80800040002000e40424800110040400046800210) (.show3 0x80800040002000e40424800110040400046800210 0x80800040002000e40424800110040400046800210 0x80800040002000e40424800110040400046800210))) rfl (by decide +kernel)
theorem racbd6 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racbd7 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racbd8 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racbd9 : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racbda : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) 5 10) :=
  closeBlock _ (.fork 469693 (.show3 0x4008000010000020000000080080000100000080100200000400009004002000002d1 0x80800040002000040404000210020400040000210 0x80800040002000040404000210020400040000210) (.show3 0x80800040002000040404000110020400040000210 0x80800040002000040404000110020400040000210 0x80800040002000040404000110020400040000210)) rfl (by decide +kernel)
theorem racbdb : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) 5 11) :=
  closeBlock _ (.fork 469949 (.show3 0x4008000010000020000000080080000100000080100200000400009004002000002d1 0x80800040002000040404000210020400040000210 0x80800040002000040404000210020400040000210) (.show3 0x80800040002000040404000110020400040000210 0x80800040002000040404000110020400040000210 0x80800040002000040404000110020400040000210)) rfl (by decide +kernel)
theorem racbdc : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racbdd : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racbde : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racbdf : dead (revise (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racbd : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 13) :=
  cases16 _ 5 (by decide) racbd0 racbd1 racbd2 racbd3 racbd4 racbd5 racbd6 racbd7 racbd8 racbd9 racbda racbdb racbdc racbdd racbde racbdf
theorem racbe : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racbf : dead (revise (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racb : dead (revise (revise (revise (seed 4) 0 10) 4 12) 6 11) :=
  cases16 _ 7 (by decide) racb0 racb1 racb2 racb3 racb4 racb5 racb6 racb7 racb8 racb9 racba racbb racbc racbd racbe racbf
theorem racc : dead (revise (revise (revise (seed 4) 0 10) 4 12) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racd : dead (revise (revise (revise (seed 4) 0 10) 4 12) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem race : dead (revise (revise (revise (seed 4) 0 10) 4 12) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem racf : dead (revise (revise (revise (seed 4) 0 10) 4 12) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rac : dead (revise (revise (seed 4) 0 10) 4 12) :=
  cases16 _ 6 (by decide) rac0 rac1 rac2 rac3 rac4 rac5 rac6 rac7 rac8 rac9 raca racb racc racd race racf
#print axioms rac
end SmallRun.Regular
