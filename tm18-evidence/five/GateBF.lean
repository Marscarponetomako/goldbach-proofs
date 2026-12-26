import RegularGate
namespace SmallRun.Regular
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
theorem rbf00 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf010 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf011 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf012 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf013 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf014 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf015 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) 5 5) :=
  closeBlock _ (.fork 103695 (.fork 103694 (.show3 0x2080004108111004500010000198 0x2080004108111004500010000198 0x2080004108111004500010000198) (.show3 0x400800001000002000000008008000010000010220040080100003c004002000002d1 0x20800dc10a711004700016800198 0x4008000010000020000000080080000100000302203c0080f00003c004002000002d1)) (.fork 124167 (.show3 0x2080004108111004500010000198 0x2080004108111004500010000198 0x2080004108111004500010000198) (.show3 0x400800001000002000000008008000010000004220010080100003d004002000002d1 0x2080084108185006100016800198 0x400800001000002000000008008000010000024220090080100003d004002000002d1))) rfl (by decide +kernel)
theorem rbf016 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf017 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) 5 7) :=
  closeBlock _ (.fork 124677 (.fork 112394 (.show3 0x2080084184105004100010000198 0x80800040002000041c02080110030400040000210 0x4008000010000020000000080080000100000280300100800200001804002000002d1) (.fork 120581 (.show3 0x2080084184105004100010000198 0x80800040002000041802080410060400040000210 0x4008000010000020000000080080000100000280200100800800003004002000002d1) (.show3 0x80800040002000e0980208e010e20400046800210 0x80800040002000e0980208e010e20400046800210 0x80800040002000e0980208e010e20400046800210))) (.fork 124682 (.fork 124679 (.show3 0x400800001000002000000008008000010000000220010080100003d004002000002d1 0x400800001000002000000008008000010000000220090080100003d004002000002d1 0x80800040002000209802080810ea0400046800210) (.show3 0x2080084184185004100010000198 0x400800001000002000000008008000010000004220090080100003d004002000002d1 0x400800001000002000000008008000010000024220010080100003d004002000002d1)) (.fork 128778 (.show3 0x2080084184185004100010000198 0x400800001000002000000008008000010000008220090080100003f004002000002d1 0x400800001000002000000008008000010000028220010080100003f004002000002d1) (.show3 0x2080084184105004100010000198 0x400800001000002000000008008000010000008220090080100003f004002000002d1 0x400800001000002000000008008000010000028220010080100003f004002000002d1)))) rfl (by decide +kernel)
theorem rbf018 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf019 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) 5 9) :=
  closeBlock _ (.show3 0x80800040002000e088e008e010e00400046800210 0x80800040002000e088e008e010e00400046800210 0x80800040002000e088e008e010e00400046800210) rfl (by decide +kernel)
theorem rbf01a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf01b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) 5 11) :=
  closeBlock _ (.fork 121605 (.fork 97030 (.show3 0x8080004000200080080408e010040400040000210 0x8080004000200080080408e010040400040000210 0x8080004000200080080408e010040400040000210) (.show3 0x80800040002000020804080210040400040000210 0x80800040002000020804080210040400040000210 0x4008000010000020000000080080000100000240200200800400002004002000002d1)) (.fork 125701 (.show3 0x208000812c921004b00010000198 0x208000812c921004b00010000198 0x80800040002000e0080408e010040400040000210) (.fork 125703 (.show3 0x400800001000002000000008008000010000000220020080100003a004002000002d1 0x4008000010000020000000080080000100000002200a0080100003a004002000002d1 0x80800040002000200804080810040400040000210) (.show3 0x80800040002000020804080810040400040000210 0x80800040002000020804080810040400040000210 0x80800040002000020804080810040400040000210)))) rfl (by decide +kernel)
theorem rbf01c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf01d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf01e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf01f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf01 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 1) :=
  cases16 _ 5 (by decide) rbf010 rbf011 rbf012 rbf013 rbf014 rbf015 rbf016 rbf017 rbf018 rbf019 rbf01a rbf01b rbf01c rbf01d rbf01e rbf01f
theorem rbf02 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf03 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf04 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf050 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) 3 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf051 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) 3 1) :=
  closeBlock _ (.fork 334602 (.fork 334595 (.fork 334592 (.fork 334094 (.show3 0x20800dc112705008700016800198 0x4008000010000020000000080080000100000082203a0080e80003a004002000002d1 0x4008000010000020000000080080000100000282203a0080e80003a004002000002d1) (.fork 334095 (.show3 0x20800dc112705008700016800198 0x4008000010000020000000080080000100000102203c0080f000034004002000002d1 0x4008000010000020000000080080000100000302203c0080f00003c004002000002d1) (.show3 0x208000c110305008700010000198 0x208000c110305008700010000198 0x208000c110305008700010000198))) (.fork 334593 (.show3 0x208000410c205008300010000198 0x208000410c205008300010000198 0x208000410c205008300010000198) (.fork 334594 (.show3 0x208000410c205008300010000198 0x208000410c205008300010000198 0x208000410c205008300010000198) (.show3 0x208004c10e305008300012000198 0x208004c10e305008300012000198 0x208004c10e305008300012000198)))) (.fork 334598 (.fork 334596 (.show3 0x208000c10c305008300010000198 0x208000c10c305008300010000198 0x208000c10c305008300010000198) (.fork 334597 (.show3 0x208000810c305008300010000198 0x208000810c305008300010000198 0x208000810c305008300010000198) (.show3 0x208000810c305008300010000198 0x208000810c305008300010000198 0x208000810c305008300010000198))) (.fork 334600 (.fork 334599 (.show3 0x208000c10c305008300010000198 0x208000c10c305008300010000198 0x208000c10c305008300010000198) (.show3 0x208008810c305008300010000198 0x208008810c305008300010000198 0x4008000010000020000000080080000100000240200200800800002004002000002d1)) (.fork 334601 (.show3 0x208001010c305008300010000198 0x208001010c305008300010000198 0x208001010c305008300010000198) (.show3 0x208001010c305008300010000198 0x208001010c305008300010000198 0x208001010c305008300010000198))))) (.fork 334851 (.fork 334605 (.fork 334603 (.show3 0x20800cc10e305008300012000198 0x20800cc10e305008300012000198 0x4008000010000020000000080080000100000280200200800800002004002000002d1) (.fork 334604 (.show3 0x208000c10c305008300010000198 0x208000c10c305008300010000198 0x208000c10c305008300010000198) (.show3 0x208002012ca05008b00010000198 0x208002012ca05008b00010000198 0x208002012ca05008b00010000198))) (.fork 334606 (.show3 0x80800040002000008804084410a40400046800210 0x80800040002000008804084410a40400046800210 0x80800040002000008804084410a40400046800210) (.fork 334607 (.show3 0x208004c10e305008300012000198 0x208004c10e305008300012000198 0x208004c10e305008300012000198) (.show3 0x208000c10c305008300010000198 0x208000c10c305008300010000198 0x208000c10c305008300010000198)))) (.fork 335361 (.fork 334859 (.show3 0x208000c120305008300010000198 0x208000c120305008300010000198 0x208000c120305008300010000198) (.fork 334862 (.show3 0x2080004120205008100010000198 0x2080004120205008100010000198 0x2080004120205008100010000198) (.show3 0x2080004120205008100010000198 0x2080004120205008100010000198 0x2080004120205008100010000198))) (.fork 335627 (.fork 335619 (.show3 0x208000410c205008300010000198 0x208000410c205008300010000198 0x208000410c205008300010000198) (.show3 0x208000c10c305008300010000198 0x208000c10c305008300010000198 0x208000c10c305008300010000198)) (.fork 335630 (.show3 0x2080004108205008100010000198 0x2080004108205008100010000198 0x2080004108205008100010000198) (.show3 0x2080004108205008100010000198 0x2080004108205008100010000198 0x2080004108205008100010000198)))))) rfl (by decide +kernel)
theorem rbf052 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) 3 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf053 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) 3 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf054 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) 3 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf055 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) 3 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf056 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) 3 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf057 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) 3 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf058 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) 3 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf059 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) 3 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf05a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) 3 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf05b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) 3 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf05c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) 3 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf05d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) 3 13) :=
  closeBlock _ (.fork 381448 (.show3 0x808000400020000488c008c410e00400046800210 0x808000400020000488c008c410e00400046800210 0x808000400020000488c008c410e00400046800210) (.show3 0x808000400020000c0c01080d102d0400040000210 0x808000400020000c0c01080d102d0400040000210 0x808000400020000c0c01080d102d0400040000210)) rfl (by decide +kernel)
theorem rbf05e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) 3 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf05f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) 3 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf05 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 5) :=
  cases16 _ 3 (by decide) rbf050 rbf051 rbf052 rbf053 rbf054 rbf055 rbf056 rbf057 rbf058 rbf059 rbf05a rbf05b rbf05c rbf05d rbf05e rbf05f
theorem rbf06 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf07 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf08 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf090 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf091 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) 5 1) :=
  closeBlock _ (.show3 0x80800040002000e088c008e010e00400046800210 0x80800040002000e088c008e010e00400046800210 0x80800040002000e088c008e010e00400046800210) rfl (by decide +kernel)
theorem rbf092 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf093 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf094 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf095 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf096 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf097 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf098 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) 5 8) :=
  closeBlock _ (.show3 0x80800040002000e0888808e010e00400046800210 0x80800040002000e0888808e010e00400046800210 0x80800040002000e0888808e010e00400046800210) rfl (by decide +kernel)
theorem rbf099 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) 5 9) :=
  closeBlock _ (.show3 0x2080090110491010400010000198 0x2080090110491010400010000198 0x4008000010000020000000080080000100000242203d0080100003d004002000002d1) rfl (by decide +kernel)
theorem rbf09a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) 5 10) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000000020020080000000a004002000002d1 0x4008000010000020000000080080000100000000200a0080000001a004002000002d1 0x80800040002000e0880408e010e40400046800210) rfl (by decide +kernel)
theorem rbf09b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf09c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf09d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) 5 13) :=
  closeBlock _ (.fork 650503 (.show3 0x80800040002000e088e008e010e00400046800210 0x80800040002000e088e008e010e00400046800210 0x80800040002000e088e008e010e00400046800210) (.show3 0x20800801204a1012800014800198 0x4008000010000020000000080080000100000040200d00801000015004002000002d1 0x4008000010000020000000080080000100000242209d0080100013d004002000002d1)) rfl (by decide +kernel)
theorem rbf09e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf09f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf09 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 9) :=
  cases16 _ 5 (by decide) rbf090 rbf091 rbf092 rbf093 rbf094 rbf095 rbf096 rbf097 rbf098 rbf099 rbf09a rbf09b rbf09c rbf09d rbf09e rbf09f
theorem rbf0a : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0b : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0c : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0d0 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0d1 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) 7 1) :=
  closeBlock _ (.show3 0x20800041a0885020100010000198 0x10087088810100008000159 0x20800041a0885020100010000198) rfl (by decide +kernel)
theorem rbf0d2 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) 7 2) :=
  closeBlock _ (.fork 882178 (.show3 0x208004c18aa09021300012000198 0x80800040002000011c0208e010230400040000210 0x208004c18aa09021300012000198) (.fork 894722 (.show3 0x2080004180881020100010000198 0x4008000010000020000000080080000100000020300900800400009804002000002d1 0x2080004180881020100010000198) (.show3 0x20800041a0885020100010000198 0x80800040002000011c02080410230400040000210 0x20800041a0885020100010000198))) rfl (by decide +kernel)
theorem rbf0d3 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0d4 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0d5 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0d6 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0d7 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0d8 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) 7 8) :=
  closeBlock _ (.show3 0x2080010108a11020400010000198 0x2080010108a11020400010000198 0x2080010108a11020400010000198) rfl (by decide +kernel)
theorem rbf0d9 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0da : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0db : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0dc : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0dd : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0de : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0df : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0d : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 13) :=
  cases16 _ 7 (by decide) rbf0d0 rbf0d1 rbf0d2 rbf0d3 rbf0d4 rbf0d5 rbf0d6 rbf0d7 rbf0d8 rbf0d9 rbf0da rbf0db rbf0dc rbf0dd rbf0de rbf0df
theorem rbf0e : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0f : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf0 : dead (revise (revise (revise (seed 4) 0 11) 4 15) 6 0) :=
  cases16 _ 1 (by decide) rbf00 rbf01 rbf02 rbf03 rbf04 rbf05 rbf06 rbf07 rbf08 rbf09 rbf0a rbf0b rbf0c rbf0d rbf0e rbf0f
theorem rbf10 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf110 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf111 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf112 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) 5 2) :=
  closeBlock _ (.fork 119317 (.fork 94742 (.show3 0x80800040002000e0010108e010010400040000210 0x80800040002000e0010108e010010400040000210 0x80800040002000e0010108e010010400040000210) (.show3 0x80800040002000020101080210010400040000210 0x80800040002000020101080210010400040000210 0x4008000010000020000000080080000100000240040080800400000804002000002d1)) (.fork 123415 (.show3 0x80800040002000a10101084110010400040000210 0x80800040002000a10101084110010400040000210 0x80800040002000a10101084110010400040000210) (.show3 0x80800040002000020101080810010400040000210 0x80800040002000020101080810010400040000210 0x80800040002000020101080810010400040000210))) rfl (by decide +kernel)
theorem rbf113 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf114 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf115 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) 5 5) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000101a0040080100003c004002000002d1 0x20800dc10a711004700016800198 0x4008000010000020000000080080000100000301e03c0080f00003c004002000002d1) rfl (by decide +kernel)
theorem rbf116 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf117 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) 5 7) :=
  closeBlock _ (.fork 124698 (.show3 0x2080084184121004100010000198 0x10886214002100008000159 0x10886214002100008000159) (.fork 128794 (.show3 0x2080084184185004100010000198 0x80800040002000040e020808100e0400040000210 0x4008000010000020000000080080000100000281f8010080100003f004002000002d1) (.show3 0x2080084184105004100010000198 0x80800040002000040e020808100e0400040000210 0x4008000010000020000000080080000100000281f8010080100003f004002000002d1))) rfl (by decide +kernel)
theorem rbf118 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf119 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) 5 9) :=
  closeBlock _ (.show3 0x2080094110595004500010000198 0x2080094110595004500010000198 0x80800040002000020a0a0808100a0400040000210) rfl (by decide +kernel)
theorem rbf11a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf11b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) 5 11) :=
  closeBlock _ (.fork 97046 (.show3 0x8080004000200080040408e010040400040000210 0x8080004000200080040408e010040400040000210 0x8080004000200080040408e010040400040000210) (.fork 125719 (.show3 0x80800040002000020404080210040400040000210 0x80800040002000020404080210040400040000210 0x4008000010000020000000080080000100000240100200800400002004002000002d1) (.show3 0x80800040002000020404080810040400040000210 0x80800040002000020404080810040400040000210 0x80800040002000020404080810040400040000210))) rfl (by decide +kernel)
theorem rbf11c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf11d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf11e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) 5 14) :=
  closeBlock _ (.fork 114199 (.show3 0x2080084184105004100010000198 0x4008000010000020000000080080000100000041ec0c0080020003d804002000002d1 0x80800040002000020b080801100b0400040000210) (.show3 0x2080084184105004100010000198 0x4008000010000020000000080080000100000041f80c0080080003f004002000002d1 0x80800040002000020e080804100e0400040000210)) rfl (by decide +kernel)
theorem rbf11f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) 5 15) :=
  closeBlock _ (.show3 0x2080084104185004100010000198 0x2080084104185004100010000198 0x80800040002000020a080808100a0400040000210) rfl (by decide +kernel)
theorem rbf11 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 1) :=
  cases16 _ 5 (by decide) rbf110 rbf111 rbf112 rbf113 rbf114 rbf115 rbf116 rbf117 rbf118 rbf119 rbf11a rbf11b rbf11c rbf11d rbf11e rbf11f
theorem rbf12 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf13 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf140 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) 3 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf141 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) 3 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf142 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) 3 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf143 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) 3 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf144 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) 3 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf145 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) 3 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf146 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) 3 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf147 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) 3 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf148 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) 3 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf149 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) 3 9) :=
  closeBlock _ (.show3 0x8080004000200004a4a0084410080400046800210 0x8080004000200004a4a0084410080400046800210 0x8080004000200004a4a0084410080400046800210) rfl (by decide +kernel)
theorem rbf14a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) 3 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf14b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) 3 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf14c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) 3 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf14d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) 3 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf14e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) 3 14) :=
  closeBlock _ (.show3 0x208008010828100a000014800198 0x208008010828100a000014800198 0x4008000010000020000000080080000100000241e8090080100003d004002000002d1) rfl (by decide +kernel)
theorem rbf14f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) 3 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf14 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 4) :=
  cases16 _ 3 (by decide) rbf140 rbf141 rbf142 rbf143 rbf144 rbf145 rbf146 rbf147 rbf148 rbf149 rbf14a rbf14b rbf14c rbf14d rbf14e rbf14f
theorem rbf150 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) 3 0) :=
  closeBlock _ (.fork 331293 (.fork 330268 (.show3 0x20800cc1ce30500a300016800198 0x400800001000002000000008008000010000010164088080b200014004002000002d1 0x4008000010000020000000080080000100000309e400808df2002bc004002000002d1) (.show3 0x20800201eca0500ab00016800198 0x104076a0804b00008000159 0x800800000400000200000c00400004008000100c80004880c04004080c8800020004000424802320)) (.fork 331295 (.show3 0x80800040002000804808088810a00400040000210 0x80800040002000804808088810a00400040000210 0x80800040002000804808088810a00400040000210) (.show3 0x8080004000200008480808c810a80400040000210 0x8080004000200008480808c810a80400040000210 0x8080004000200008480808c810a80400040000210))) rfl (by decide +kernel)
theorem rbf151 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) 3 1) :=
  closeBlock _ (.fork 334608 (.show3 0x80800040002000044404084410a40400040000210 0x80800040002000044404084410a40400040000210 0x80800040002000044404084410a40400040000210) (.show3 0x208000410c205008300010000198 0x208000410c205008300010000198 0x80800040002000884404084410a40400040000210)) rfl (by decide +kernel)
theorem rbf152 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) 3 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf153 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) 3 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf154 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) 3 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf155 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) 3 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf156 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) 3 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf157 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) 3 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf158 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) 3 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf159 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) 3 9) :=
  closeBlock _ (.fork 366874 (.fork 365086 (.show3 0x20800201eca1100ae00016800198 0x104076a2004e00008000159 0x200800000200140008011000084e020108e82a100000824c001408022a8) (.show3 0x20800d81db61100b600016800198 0x400800001000002000000008008000010000010064088080d000024004002000002d1 0x4008000010000020000000080080000100000301e4008080f00003c004002000002d1)) (.fork 367128 (.show3 0x80800040002000044404080410240400040000210 0x80800040002000044404080410240400040000210 0x80800040002000044404080410240400040000210) (.show3 0x208001014121100a400014800198 0x208001014121100a400014800198 0x208001014121100a400014800198))) rfl (by decide +kernel)
theorem rbf15a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) 3 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf15b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) 3 11) :=
  closeBlock _ (.show3 0x80800040002000044404080410240400040000210 0x80800040002000044404080410240400040000210 0x80800040002000044404080410240400040000210) rfl (by decide +kernel)
theorem rbf15c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) 3 12) :=
  closeBlock _ (.fork 379417 (.fork 379162 (.fork 377631 (.show3 0x80800040002000046501080c10250400040000210 0x80800040002000046501080c10250400040000210 0x80800040002000046501080c10250400040000210) (.show3 0x2080028128a21008a00010000198 0x2080028128a21008a00010000198 0x2080028128a21008a00010000198)) (.fork 379411 (.show3 0x80800040002000044404080810240400040000210 0x80800040002000044404080810240400040000210 0x80800040002000044404080810240400040000210) (.fork 379416 (.show3 0x80800040002000016504080c10250400040000210 0x80800040002000016504080c10250400040000210 0x80800040002000016504080c10250400040000210) (.show3 0x208001014122100a800014800198 0x208001014122100a800014800198 0x208001014122100a800014800198)))) (.fork 379423 (.fork 379422 (.show3 0x80800040002000044404080810240400040000210 0x80800040002000044404080810240400040000210 0x80800040002000044404080810240400040000210) (.show3 0x80800040002000084c04084c10ac0400040000210 0x80800040002000084c04084c10ac0400040000210 0x80800040002000084c04084c10ac0400040000210)) (.fork 379674 (.show3 0x80800040002000084c04084c10ac0400040000210 0x80800040002000084c04084c10ac0400040000210 0x80800040002000084c04084c10ac0400040000210) (.fork 380447 (.show3 0x80800040002000044404080810240400040000210 0x80800040002000044404080810240400040000210 0x80800040002000044404080810240400040000210) (.show3 0x80800040002000084808084810a80400040000210 0x80800040002000084808084810a80400040000210 0x80800040002000084808084810a80400040000210))))) rfl (by decide +kernel)
theorem rbf15d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) 3 13) :=
  closeBlock _ (.fork 383762 (.fork 383258 (.show3 0x20800c01c222100a800016800198 0x4008000010000020000000080080000100000081c8090080e400039004002000002d1 0x400800001000002000000008008000010000028188010080c400031004002000002d1) (.show3 0x80800040002000044404088410240400040000210 0x80800040002000044404088410240400040000210 0x80800040002000044404088410240400040000210)) (.fork 384018 (.show3 0x20800ec1efb2100bb00016800198 0x4008000010000020000000080080000100000021d00a0080e80003a004002000002d1 0x400800001000002000000008008000010000022010020080c800022004002000002d1) (.show3 0x20800ec123b2100bb00016800198 0x105870b4004b00008000159 0x800800000400000200000001c00040008e00100e40004001c48c48080e41000e000400046e802320))) rfl (by decide +kernel)
theorem rbf15e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) 3 14) :=
  closeBlock _ (.show3 0x80800040002000024a0a080810220400040000210 0x4008000010000020000000080080000100000041e83d00801000001004002000002d1 0x80800040002000024a0a080810220400040000210) rfl (by decide +kernel)
theorem rbf15f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) 3 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf15 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 5) :=
  cases16 _ 3 (by decide) rbf150 rbf151 rbf152 rbf153 rbf154 rbf155 rbf156 rbf157 rbf158 rbf159 rbf15a rbf15b rbf15c rbf15d rbf15e rbf15f
theorem rbf160 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) 3 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf161 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) 3 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf162 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) 3 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf163 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) 3 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf164 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) 3 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf165 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) 3 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf166 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) 3 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf167 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) 3 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf168 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) 3 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf169 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) 3 9) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000100a00400801000009004002000002d1 0x20800d810a611098600016800198 0x4008000010000020000000080080000100000301e03c0080f000001004002000002d1) rfl (by decide +kernel)
theorem rbf16a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) 3 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf16b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) 3 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf16c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) 3 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf16d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) 3 13) :=
  closeBlock _ (.fork 448282 (.show3 0x4008000010000020000000080080000100000e41cc008080e400009004002000002d1 0x4008000010000020000000080080000100000c41cc088080c400001004002000002d1 0x20800081ec921006b00016800198) (.show3 0x2080084184121004100010000198 0x4008000010000020000000080080000100000081c8090080e400001004002000002d1 0x400800001000002000000008008000010000028188010080c400001004002000002d1)) rfl (by decide +kernel)
theorem rbf16e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) 3 14) :=
  closeBlock _ (.show3 0x80800040002000020a0a080810020400040000210 0x4008000010000020000000080080000100000041e83d00801000001004002000002d1 0x80800040002000020a0a080810020400040000210) rfl (by decide +kernel)
theorem rbf16f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) 3 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf16 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 6) :=
  cases16 _ 3 (by decide) rbf160 rbf161 rbf162 rbf163 rbf164 rbf165 rbf166 rbf167 rbf168 rbf169 rbf16a rbf16b rbf16c rbf16d rbf16e rbf16f
theorem rbf170 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) 3 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf171 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) 3 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf172 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) 3 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf173 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) 3 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf174 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) 3 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf175 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) 3 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf176 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) 3 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf177 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) 3 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf178 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) 3 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf179 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) 3 9) :=
  closeBlock _ (.show3 0x800800000400000200000001000f69008000100002004001f69000080f6900002004000424802320 0x20800d810a611088600016800198 0x10b04462004600008000159) rfl (by decide +kernel)
theorem rbf17a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) 3 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf17b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) 3 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf17c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) 3 12) :=
  closeBlock _ (.fork 508437 (.fork 508436 (.show3 0x808000400020000d0d01080d10020400040000210 0x40080000100000200000000800800001000003a0740880803a00001004002000002d1 0x40080000100000200000000800800001000003a0340080801a00001004002000002d1) (.show3 0x808000400020000d0d01080d10020400040000210 0x40080000100000200000000800800001000003a0740880803a00001004002000002d1 0x20800081c6a2108aa00016800198)) (.fork 508444 (.show3 0x4008000010000020000000080080000100002a62b40080815a00009004002000002d1 0x4008000010000020000000080080000100000660740880803a00001004002000002d1 0x20800081c6a2108aa00016800198) (.fork 508445 (.show3 0x808000400020000d0d01080d10020400040000210 0x40080000100000200000000800800001000003a0740880803a00001004002000002d1 0x40080000100000200000000800800001000003a0340080801a00001004002000002d1) (.show3 0x800800000400000200000f009000010809001000200402200010010808400000200400046e822320 0x10406284010800008000159 0x800800000400000200000f009000010809001000200402200010010808400000200400046e822320)))) rfl (by decide +kernel)
theorem rbf17d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) 3 13) :=
  closeBlock _ (.fork 512540 (.fork 512529 (.show3 0x4008000010000020000000080080000100000041a80400808400009004002000002d1 0x4008000010000020000000080080000100000041e80c0080c400001004002000002d1 0x4008000010000020000000080080000100000241e8040080e400001004002000002d1) (.fork 512534 (.show3 0x4008000010000020000000080080000100000e61cc008080e400009004002000002d1 0x4008000010000020000000080080000100000e61cc088080c400001004002000002d1 0x4008000010000020000000080080000100000e618c008080c400001004002000002d1) (.show3 0x4008000010000020000000080080000100000041cc008080e400009004002000002d1 0x4008000010000020000000080080000100000041cc088080c400001004002000002d1 0x40080000100000200000000800800001000002418c008080c400001004002000002d1))) (.fork 512541 (.show3 0x200800000200184008021000200802010042082000082008001020022a8 0x10406284010800008000159 0x200800000200184008021000200802010042082000082008001020022a8) (.fork 514581 (.show3 0x4008000010000020000000080080000100000e41cc008080e400009004002000002d1 0x4008000010000020000000080080000100000c41cc088080c400001004002000002d1 0x4008000010000020000000080080000100000e418c008080c400001004002000002d1) (.show3 0x4008000010000020000000080080000100000081900200808800009004002000002d1 0x4008000010000020000000080080000100000e81d00a0080e800001004002000002d1 0x20800081eea2108aa00016800198)))) rfl (by decide +kernel)
theorem rbf17e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) 3 14) :=
  closeBlock _ (.fork 518167 (.fork 518162 (.show3 0x80800040002000c0e8e0080810020400046800210 0x80800040002000c0e8e0080810020400046800210 0x80800040002000c0e8e0080810020400046800210) (.show3 0x80800040002000010808080810020400040000210 0x80800040002000010808080810020400040000210 0x4008000010000020000000080080000100000220200400801000001004002000002d1)) (.fork 518418 (.show3 0x80800040002000020808080810020400040000210 0x4008000010000020000000080080000100000040600c00801000001004002000002d1 0x80800040002000020808080810020400040000210) (.fork 518423 (.show3 0x80800040002000010b0b080810020400040000210 0x4008000010000020000000080080000100000021ec3d80801000001004002000002d1 0x4008000010000020000000080080000100000221ec3d80801000001004002000002d1) (.show3 0x80800040002000020a0a080810020400040000210 0x4008000010000020000000080080000100000041e83d00801000001004002000002d1 0x80800040002000020a0a080810020400040000210)))) rfl (by decide +kernel)
theorem rbf17f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) 3 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf17 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 7) :=
  cases16 _ 3 (by decide) rbf170 rbf171 rbf172 rbf173 rbf174 rbf175 rbf176 rbf177 rbf178 rbf179 rbf17a rbf17b rbf17c rbf17d rbf17e rbf17f
theorem rbf18 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf190 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) 5 0) :=
  closeBlock _ (.show3 0x2080094104595010500010000198 0x2080094104595010500010000198 0x4008000010000020000000080080000100000240a00400801000009004002000002d1) rfl (by decide +kernel)
theorem rbf191 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) 5 1) :=
  closeBlock _ (.show3 0x80800040002000020808080810020400040000210 0x2080094104595010500010000198 0x80800040002000020808080810020400040000210) rfl (by decide +kernel)
theorem rbf192 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) 5 2) :=
  closeBlock _ (.show3 0x80800040002000e0c10108e010e00400046800210 0x80800040002000e0c10108e010e00400046800210 0x80800040002000e0c10108e010e00400046800210) rfl (by decide +kernel)
theorem rbf193 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf194 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf195 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf196 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf197 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) 5 7) :=
  closeBlock _ (.show3 0x100200048040008020840a204081440080080400008200226b 0x200800008001010000005001004000010800400040010040001000222a8 0x10a04840808400008000159) rfl (by decide +kernel)
theorem rbf198 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) 5 8) :=
  closeBlock _ (.show3 0x80800040002000020808080810020400040000210 0x2080090110491010400010000198 0x80800040002000020808080810020400040000210) rfl (by decide +kernel)
theorem rbf199 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf19a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf19b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf19c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf19d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf19e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf19f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf19 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 9) :=
  cases16 _ 5 (by decide) rbf190 rbf191 rbf192 rbf193 rbf194 rbf195 rbf196 rbf197 rbf198 rbf199 rbf19a rbf19b rbf19c rbf19d rbf19e rbf19f
theorem rbf1a : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 10) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000041a8250080100000a004002000002d1 0x4008000010000020000000080080000100000041e83d00801000002004002000002d1 0x80800040002000020a0a080810040400040000210) rfl (by decide +kernel)
theorem rbf1b : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 11) :=
  closeBlock _ (.show3 0x80800040002000042424080810040400040000210 0x80800040002000042424080810040400040000210 0x80800040002000042424080810040400040000210) rfl (by decide +kernel)
theorem rbf1c0 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1c1 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) 7 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1c2 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1c3 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1c4 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1c5 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1c6 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1c7 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1c8 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1c9 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) 7 9) :=
  closeBlock _ (.show3 0x80800040002000042602080410180400040000210 0x80800040002000042602080410180400040000210 0x4008000010000020000000080080000100000280580100800800004004002000002d1) rfl (by decide +kernel)
theorem rbf1ca : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) 7 10) :=
  closeBlock _ (.fork 812314 (.fork 804122 (.fork 791834 (.show3 0x80080000040000020000000400420400800410008000400420420008008c00008004000400002320 0x20800c410a805023100016800198 0x80080000040000020000000400420400800410008000400420420008008c00008004000400002320) (.fork 800026 (.show3 0x100080000010000002000000400000080000010000000001000400000027e93e00008fd200020b000400806800353 0x8080004000200004e4e008e410880400046800210 0x8080004000200004e4e008e410880400046800210) (.show3 0x800800000400000200000004e04080080010100080040004080200080010000e840400046e822320 0x20800c410a8e5023900016800198 0x2008000040001008088410002210840100820886000022180016e8022a8))) (.fork 807962 (.show3 0x80800040002000042420080010080400040000210 0x80800040002000042420080010080400040000210 0x80800040002000042420080010080400040000210) (.fork 808218 (.show3 0x8080004000200004848008e010880400046800210 0x8080004000200004848008e010880400046800210 0x8080004000200004848008e010880400046800210) (.show3 0x400800001000002000000008008000010000008090000080000000c004002000002d1 0x8080004000200004e4e008e010880400046800210 0x8080004000200004e4e008e010880400046800210)))) (.fork 824602 (.fork 816410 (.show3 0x80800040002000042622080210180400040000210 0x20800c410a801023100016800198 0x4008000010000020000000080080000100000280580100800400004004002000002d1) (.fork 820506 (.show3 0x80800040002000042622080210180400040000210 0x20800c410a881023100016800198 0x4008000010000020000000080080000100000280580100800400004004002000002d1) (.show3 0x100080000010000002000000400000080000010000000001000400000027e93e00008fd200020b000400806800353 0x8080004000200004e4e008e410880400046800210 0x8080004000200004e4e008e410880400046800210))) (.fork 845082 (.fork 828698 (.show3 0x8080004000200004a4a0084410880400046800210 0x8080004000200004a4a0084410880400046800210 0x8080004000200004a4a0084410880400046800210) (.show3 0x80800040002000042420080410080400040000210 0x80800040002000042420080410080400040000210 0x80800040002000042420080410080400040000210)) (.fork 849178 (.show3 0x80800040002000042424080810080400040000210 0x80800040002000042424080810080400040000210 0x80800040002000042424080810080400040000210) (.show3 0x80800040002000042424080810080400040000210 0x80800040002000042424080810080400040000210 0x80800040002000042424080810080400040000210))))) rfl (by decide +kernel)
theorem rbf1cb : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1cc : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1cd : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1ce : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) 7 14) :=
  closeBlock _ (.fork 829214 (.show3 0x4000800000010000000200000000000800080000001000000001008200040008000000000040004001000200000080001000000840040020000023e1 0x20800fc10bf11023f00016800198 0x400080000001000000020000000000080008000000100000000105c20384000800000000384000402101c2000000800e1000007840040020000023e1) (.show3 0x20800001a0885020000010000198 0x10007088810000008000159 0x20800001a0885020000010000198)) rfl (by decide +kernel)
theorem rbf1cf : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1c : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 12) :=
  cases16 _ 7 (by decide) rbf1c0 rbf1c1 rbf1c2 rbf1c3 rbf1c4 rbf1c5 rbf1c6 rbf1c7 rbf1c8 rbf1c9 rbf1ca rbf1cb rbf1cc rbf1cd rbf1ce rbf1cf
theorem rbf1d0 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1d1 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) 7 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1d2 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1d3 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1d4 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1d5 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1d6 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1d7 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) 7 7) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000041a8040080d40003d004002000002d1 0x4008000010000020000000080080000100000041e80c0080f40003d004002000002d1 0x4008000010000020000000080080000100000241e8040080f40003d004002000002d1) rfl (by decide +kernel)
theorem rbf1d8 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) 7 8) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000044088010080100002c004002000002d1 0x4008000010000020000000080080000100000a41480900801000014004002000002d1 0x4008000010000020000000080080000100000a41480100801000014004002000002d1) rfl (by decide +kernel)
theorem rbf1d9 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) 7 9) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000008098010080080002b004002000002d1 0x80800040002000040602080410060400040000210 0x4008000010000020000000080080000100000281180100800800013004002000002d1) rfl (by decide +kernel)
theorem rbf1da : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) 7 10) :=
  closeBlock _ (.fork 902938 (.show3 0x400800001000002000000008008000010000008098010080080002b004002000002d1 0x80800040002000040602080410060400040000210 0x4008000010000020000000080080000100000281180100800800013004002000002d1) (.show3 0x20080000a001084280021002008084010800800200020280001208222a8 0x100008000000010000000020000000040000000080000000100000000000010000400000000027ee900004000800400000002400004000200e8802400080ffd200003ff4800400806e802463 0x10000800000001000000002000000004000000008000000010000000000001000040000000002002900004000800400000004400004008200288004000800052000000148004008000002463)) rfl (by decide +kernel)
theorem rbf1db : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) 7 11) :=
  closeBlock _ (.show3 0x20800001a0885020000010000198 0x80800040002000040602080410060400040000210 0x20800001a0885020000010000198) rfl (by decide +kernel)
theorem rbf1dc : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1dd : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) 7 13) :=
  closeBlock _ (.show3 0x20800201a0885020800010000198 0x80800040002000060602080410060400040000210 0x20800201a0885020800010000198) rfl (by decide +kernel)
theorem rbf1de : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1df : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1d : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 13) :=
  cases16 _ 7 (by decide) rbf1d0 rbf1d1 rbf1d2 rbf1d3 rbf1d4 rbf1d5 rbf1d6 rbf1d7 rbf1d8 rbf1d9 rbf1da rbf1db rbf1dc rbf1dd rbf1de rbf1df
theorem rbf1e : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 14) :=
  closeBlock _ (.show3 0x80800040002000c0e0e008e010080400046800210 0x80800040002000c0e0e008e010080400046800210 0x80800040002000c0e0e008e010080400046800210) rfl (by decide +kernel)
theorem rbf1f0 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1f1 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) 7 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1f2 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1f3 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1f4 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1f5 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) 7 5) :=
  closeBlock _ (.show3 0x80800040002000e0e0c0080410080400046800210 0x80800040002000e0e0c0080410080400046800210 0x80800040002000e0e0c0080410080400046800210) rfl (by decide +kernel)
theorem rbf1f6 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1f7 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1f8 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1f9 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1fa : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1fb : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1fc : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1fd : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) 7 13) :=
  closeBlock _ (.show3 0x20800201a0885020800010000198 0x80800040002000060602080410080400040000210 0x20800201a0885020800010000198) rfl (by decide +kernel)
theorem rbf1fe : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) 7 14) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000100a0040080100000c004002000002d1 0x20800d810a611098600016800198 0x4008000010000020000000080080000100000301e03c0080f000004004002000002d1) rfl (by decide +kernel)
theorem rbf1ff : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf1f : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) 1 15) :=
  cases16 _ 7 (by decide) rbf1f0 rbf1f1 rbf1f2 rbf1f3 rbf1f4 rbf1f5 rbf1f6 rbf1f7 rbf1f8 rbf1f9 rbf1fa rbf1fb rbf1fc rbf1fd rbf1fe rbf1ff
theorem rbf1 : dead (revise (revise (revise (seed 4) 0 11) 4 15) 6 1) :=
  cases16 _ 1 (by decide) rbf10 rbf11 rbf12 rbf13 rbf14 rbf15 rbf16 rbf17 rbf18 rbf19 rbf1a rbf1b rbf1c rbf1d rbf1e rbf1f
theorem rbf2 : dead (revise (revise (revise (seed 4) 0 11) 4 15) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf3 : dead (revise (revise (revise (seed 4) 0 11) 4 15) 6 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf40 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf410 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf411 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf412 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf413 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf414 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf415 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf416 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf417 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf418 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf419 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf41a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf41b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf41c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf41d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) 1 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf41e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf41f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf41 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 1) :=
  cases16 _ 1 (by decide) rbf410 rbf411 rbf412 rbf413 rbf414 rbf415 rbf416 rbf417 rbf418 rbf419 rbf41a rbf41b rbf41c rbf41d rbf41e rbf41f
theorem rbf42 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf43 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf44 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf45 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf46 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf47 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf48 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf490 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf491 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf492 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf493 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf494 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf495 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf496 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf497 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf498 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf499 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf49a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf49b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf49c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf49d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf49e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf49f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf49 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 9) :=
  cases16 _ 5 (by decide) rbf490 rbf491 rbf492 rbf493 rbf494 rbf495 rbf496 rbf497 rbf498 rbf499 rbf49a rbf49b rbf49c rbf49d rbf49e rbf49f
theorem rbf4a : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4b : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4c : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4d0 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4d1 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) 7 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4d2 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4d3 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4d4 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4d5 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4d6 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4d7 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4d8 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4d9 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4da : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4db : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4dc : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4dd : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4de : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4df : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4d : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 13) :=
  cases16 _ 7 (by decide) rbf4d0 rbf4d1 rbf4d2 rbf4d3 rbf4d4 rbf4d5 rbf4d6 rbf4d7 rbf4d8 rbf4d9 rbf4da rbf4db rbf4dc rbf4dd rbf4de rbf4df
theorem rbf4e : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4f : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) 3 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf4 : dead (revise (revise (revise (seed 4) 0 11) 4 15) 6 4) :=
  cases16 _ 3 (by decide) rbf40 rbf41 rbf42 rbf43 rbf44 rbf45 rbf46 rbf47 rbf48 rbf49 rbf4a rbf4b rbf4c rbf4d rbf4e rbf4f
theorem rbf500 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf501 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) 1 1) :=
  closeBlock _ (.show3 0x80800040002000c0e004080810040400046800210 0x80800040002000c0e004080810040400046800210 0x80800040002000c0e004080810040400046800210) rfl (by decide +kernel)
theorem rbf502 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) 1 2) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000080100200801800008804002000002d1 0x4008000010000020000000080080000100000e81d00a00801800000804002000002d1 0x20800202ec9050efb00012800198) rfl (by decide +kernel)
theorem rbf503 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) 1 3) :=
  closeBlock _ (.show3 0x20800202ec905022900012800198 0x4008000010000020000000080080000100000e81d00a00801800000804002000002d1 0x20800202ec905022900012800198) rfl (by decide +kernel)
theorem rbf504 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf505 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf506 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf507 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf508 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) 1 8) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000008010010080100000a004002000002d1 0x80800040002000042402080810340400040000210 0x400800001000002000000008008000010000028050010080100000a004002000002d1) rfl (by decide +kernel)
theorem rbf509 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf50a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf50b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf50c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf50d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) 1 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf50e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf50f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf50 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 0) :=
  cases16 _ 1 (by decide) rbf500 rbf501 rbf502 rbf503 rbf504 rbf505 rbf506 rbf507 rbf508 rbf509 rbf50a rbf50b rbf50c rbf50d rbf50e rbf50f
theorem rbf510 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf511 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf512 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf513 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf514 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf515 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf516 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf517 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf518 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) 1 8) :=
  closeBlock _ (.fork 532049 (.fork 531038 (.fork 531037 (.show3 0x400800001000002000000008008000010000010120040080500002c004002000002d1 0x4008000010000020000000080080000100000109a03c008af000174004002000002d1 0x2080040212105010400012800198) (.show3 0x400800001000002000000008008000010000008110020080480002e004002000002d1 0x4008000010000020000000080080000100000e81d00a0080e80003e004002000002d1 0x20800202fc905013f00012800198)) (.fork 532048 (.show3 0x400800001000002000000008008000010000010130020080580002e004002000002d1 0x4008000010000020000000080080000100000101f00a0080f80003e004002000002d1 0x2080040296105012500012800198) (.show3 0x100080000010000002000000400000080000010000000001000400000040020010008014000003000400800000353 0x1000080a08040080008040088008150800008040008000226b 0x1000080a080400800080480880081508000080400080002269))) (.fork 532058 (.fork 532050 (.show3 0x4008000010000020000000080080000100000d01a0040080d00003c004002000002d1 0x4008000010000020000000080080000100000f01e00c0080f00003c004002000002d1 0x4008000010000020000000080080000100000f01e0040080f00003c004002000002d1) (.show3 0x4008000010000020000000080080000100000021c4040080f200038804002000002d1 0x4008000010000020000000080080000100000021840c0080f200030804002000002d1 0x4008000010000020000000080080000100000221c4040080f200038804002000002d1)) (.fork 532059 (.show3 0x400800001000002000000008008000010000008110040080500002a004002000002d1 0x4008000010000020000000080080000100000080900c0080b000012004002000002d1 0x400800001000002000000008008000010000028150040080500002a004002000002d1) (.fork 532063 (.show3 0x400800001000002000000008008000010000008110040080500002a004002000002d1 0x4008000010000020000000080080000100000080900c0080b000012004002000002d1 0x400800001000002000000008008000010000028150040080500002a004002000002d1) (.show3 0x400800001000002000000008008000010000010120040080500002c004002000002d1 0x4008000010000020000000080080000100000100a00c0080b000014004002000002d1 0x4008000010000020000000080080000100000301e0040080f00003c004002000002d1))))) rfl (by decide +kernel)
theorem rbf519 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf51a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf51b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf51c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf51d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) 1 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf51e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) 1 14) :=
  closeBlock _ (.show3 0x80800040002000082801080910080400040000210 0x80800040002000082801080910080400040000210 0x80800040002000082801080910080400040000210) rfl (by decide +kernel)
theorem rbf51f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf51 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 1) :=
  cases16 _ 1 (by decide) rbf510 rbf511 rbf512 rbf513 rbf514 rbf515 rbf516 rbf517 rbf518 rbf519 rbf51a rbf51b rbf51c rbf51d rbf51e rbf51f
theorem rbf52 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 2) :=
  closeBlock _ (.show3 0x8080004000200004e0c0080110c00400046800210 0x8080004000200004e0c0080110c00400046800210 0x8080004000200004e0c0080110c00400046800210) rfl (by decide +kernel)
theorem rbf530 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf531 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) 1 1) :=
  closeBlock _ (.fork 80478 (.show3 0x80800040002000c42404080110040400040000210 0x80800040002000c42404080110040400040000210 0x80800040002000c42404080110040400040000210) (.fork 81495 (.show3 0x80800040002000082404080110040400040000210 0x80800040002000082404080110040400040000210 0x80800040002000082404080110040400040000210) (.show3 0x4008000010000020000000080080000100000041ec040080020003d804002000002d1 0x4008000010000020000000080080000100000041ec0c0080020003d804002000002d1 0x80800040002000022b080801100b0400040000210))) rfl (by decide +kernel)
theorem rbf532 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf533 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf534 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf535 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf536 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf537 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf538 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf539 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf53a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf53b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf53c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf53d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) 1 13) :=
  closeBlock _ (.show3 0x8080004000200004e080080110c00400046800210 0x8080004000200004e080080110c00400046800210 0x8080004000200004e080080110c00400046800210) rfl (by decide +kernel)
theorem rbf53e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf53f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf53 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 3) :=
  cases16 _ 1 (by decide) rbf530 rbf531 rbf532 rbf533 rbf534 rbf535 rbf536 rbf537 rbf538 rbf539 rbf53a rbf53b rbf53c rbf53d rbf53e rbf53f
theorem rbf54 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf55 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf56 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf57 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf58 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 8) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000021e4108080fa0000c004002000002d1 0x4008000010000020000000080080000100000021e4088080fa00004004002000002d1 0x4008000010000020000000080080000100000221e4088080fa00004004002000002d1) rfl (by decide +kernel)
theorem rbf590 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) 5 0) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000008020040080080000c004002000002d1 0x4008000010000020000000080080000100000081602c00804800004004002000002d1 0x4008000010000020000000080080000100000280a0140080a800004004002000002d1) rfl (by decide +kernel)
theorem rbf591 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf592 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf593 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf594 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf595 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf596 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf597 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf598 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf599 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) 5 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf59a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf59b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf59c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf59d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf59e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) 5 14) :=
  closeBlock _ (.show3 0x800800000400000200000e00e00008080080100e80040080200008080e000000080400046a822320 0x800800000400000200000e00e00008080080100e80040080200008080e000000080400046a822320 0x800800000400000200000e00e00008080080100e80040080200008080e000000080400046a822320) rfl (by decide +kernel)
theorem rbf59f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf59 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 9) :=
  cases16 _ 5 (by decide) rbf590 rbf591 rbf592 rbf593 rbf594 rbf595 rbf596 rbf597 rbf598 rbf599 rbf59a rbf59b rbf59c rbf59d rbf59e rbf59f
theorem rbf5a : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 10) :=
  closeBlock _ (.fork 893279 (.fork 893273 (.show3 0x80800040002000a0a080080410400400046800210 0x80800040002000a0a080080410400400046800210 0x80800040002000a0a080080410400400046800210) (.show3 0x8080004000200000a080080410400400046800210 0x8080004000200000a080080410400400046800210 0x8080004000200000a080080410400400046800210)) (.fork 895313 (.show3 0x20800e8207ae9023a00012800198 0x4008000010000020000000080080000100000101602c00800800014004002000002d1 0x4008000010000020000000080080000100000301e03c0080080003c004002000002d1) (.fork 958813 (.show3 0x8080004000200080a080080410400400046800210 0x8080004000200080a080080410400400046800210 0x8080004000200080a080080410400400046800210) (.show3 0x80800040002000c0e0c0080410080400046800210 0x80800040002000c0e0c0080410080400046800210 0x80800040002000c0e0c0080410080400046800210)))) rfl (by decide +kernel)
theorem rbf5b0 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5b1 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) 5 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5b2 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5b3 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5b4 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5b5 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) 5 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5b6 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5b7 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5b8 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5b9 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) 5 9) :=
  closeBlock _ (.show3 0x80800040002000012707080410020400040000210 0x2080090210411090400010000198 0x4008000010000020000000080080000100000221dc3b80800800001004002000002d1) rfl (by decide +kernel)
theorem rbf5ba : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5bb : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5bc : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5bd : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5be : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5bf : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5b : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 11) :=
  cases16 _ 5 (by decide) rbf5b0 rbf5b1 rbf5b2 rbf5b3 rbf5b4 rbf5b5 rbf5b6 rbf5b7 rbf5b8 rbf5b9 rbf5ba rbf5bb rbf5bc rbf5bd rbf5be rbf5bf
theorem rbf5c0 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5c1 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) 7 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5c2 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5c3 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5c4 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5c5 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5c6 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5c7 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5c8 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5c9 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5ca : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5cb : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5cc : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5cd : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5ce : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5cf : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5c : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 12) :=
  cases16 _ 7 (by decide) rbf5c0 rbf5c1 rbf5c2 rbf5c3 rbf5c4 rbf5c5 rbf5c6 rbf5c7 rbf5c8 rbf5c9 rbf5ca rbf5cb rbf5cc rbf5cd rbf5ce rbf5cf
theorem rbf5d0 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) 7 0) :=
  closeBlock _ (.fork 709712 (.fork 577872 (.fork 186960 (.fork 121424 (.show3 0x2080004210921004500010000198 0x2080004210921004500010000198 0x2080004210921004500010000198) (.fork 122448 (.show3 0x100800010000200004000042a00808a4040080400080000254 0x1008b694002900008000159 0x4008000010000020000000080080000100000301e0020080f000002004002000002d1) (.show3 0x800800000400000200000e00c00008080e00100e80040080200008080c000000080400046a822320 0x1008a294002100008000159 0x800800000400000200000e00c00008080e00100e80040080200008080c000000080400046a822320))) (.fork 251984 (.show3 0x4008000010000020000000080080000100000180300200801800008804002000002d1 0x4008000010000020000000080080000100000181f00a0080f800000804002000002d1 0x4008000010000020000000080080000100000381f0020080f800000804002000002d1) (.fork 252496 (.show3 0x2080004210c21010500010000198 0x2080004210c21010500010000198 0x2080004210c21010500010000198) (.show3 0x4008000010000020000000080080000100000180300200801800008804002000002d1 0x4008000010000020000000080080000100000181f00a0080f800000804002000002d1 0x4008000010000020000000080080000100000381f0020080f800000804002000002d1)))) (.fork 708688 (.fork 578384 (.show3 0x2080004204c21010500010000198 0x2080004204c21010500010000198 0x2080004204c21010500010000198) (.fork 579920 (.show3 0x2080004210c21010500010000198 0x2080004210c21010500010000198 0x2080004210c21010500010000198) (.show3 0x2080004210c21010500010000198 0x2080004210c21010500010000198 0x2080004210c21010500010000198))) (.fork 709200 (.fork 708944 (.show3 0x400800001000002000000008008000010000010020040080100000a004002000002d1 0x4008000010000020000000080080000100000100200c00801000002004002000002d1 0x4008000010000020000000080080000100000301e0040080f000002004002000002d1) (.show3 0x8080004000200008a800084810040400046800210 0x8080004000200008a800084810040400046800210 0x4008000010000020000000080080000100000301e0000080f000002004002000002d1)) (.fork 709456 (.show3 0x400800001000002000000008008000010000010020008080100000a004002000002d1 0x4008000010000020000000080080000100000100200880801000002004002000002d1 0x4008000010000020000000080080000100000301e0008080f000002004002000002d1) (.show3 0x400800001000002000000008008000010000010020008080100000a004002000002d1 0x4008000010000020000000080080000100000100200880801000002004002000002d1 0x4008000010000020000000080080000100000301e0008080f000002004002000002d1))))) (.fork 711504 (.fork 710480 (.fork 709968 (.show3 0x2080004209a2104a900010800198 0x2080004209a2104a900010800198 0x4008000010000020000000080080000100000301e07c0080f000002004002000002d1) (.fork 710224 (.show3 0x2080004209a2104a900010800198 0x2080004209a2104a900010800198 0x4008000010000020000000080080000100000301e03c0080f000002004002000002d1) (.show3 0x2080004209a2104a900010800198 0x2080004209a2104a900010800198 0x4008000010000020000000080080000100000301e0010080f000002004002000002d1))) (.fork 710992 (.fork 710736 (.show3 0x400800001000002000000008008000010000010020010080100000a004002000002d1 0x4008000010000020000000080080000100000100200900801000002004002000002d1 0x4008000010000020000000080080000100000301e0010080f000002004002000002d1) (.show3 0x2080004211a2106ad00010800198 0x2080004211a2106ad00010800198 0x4008000010000020000000080080000100000301e07c0080f000002004002000002d1)) (.fork 711248 (.show3 0x2080004211a2106ad00010800198 0x2080004211a2106ad00010800198 0x4008000010000020000000080080000100000301e03c0080f000002004002000002d1) (.show3 0x2080004249a2104a900010800198 0x2080004249a2104a900010800198 0x4008000010000020000000080080000100000301e0020080f000002004002000002d1)))) (.fork 712272 (.fork 711760 (.show3 0x400800001000002000000008008000010000010020020080100000a004002000002d1 0x4008000010000020000000080080000100000100200a00801000002004002000002d1 0x4008000010000020000000080080000100000301e0020080f000002004002000002d1) (.fork 712016 (.show3 0x2080004221a2104a900010800198 0x2080004221a2104a900010800198 0x4008000010000020000000080080000100000301e07c0080f000002004002000002d1) (.show3 0x2080004221a2104a900010800198 0x2080004221a2104a900010800198 0x4008000010000020000000080080000100000301e03c0080f000002004002000002d1))) (.fork 776272 (.fork 712528 (.show3 0x400800001000002000000008008000010000010020040080100000a004002000002d1 0x4008000010000020000000080080000100000100200c00801000002004002000002d1 0x4008000010000020000000080080000100000301e0040080f000002004002000002d1) (.show3 0x2080004269a2104a900010800198 0x2080004269a2104a900010800198 0x4008000010000020000000080080000100000301e0040080f000002004002000002d1)) (.fork 776784 (.show3 0x2080004210d21014500010000198 0x2080004210d21014500010000198 0x2080004210d21014500010000198) (.show3 0x400800001000002000000008008000010000010020020080100000a004002000002d1 0x4008000010000020000000080080000100000100200a00801000002004002000002d1 0x4008000010000020000000080080000100000301e0020080f000002004002000002d1)))))) rfl (by decide +kernel)
theorem rbf5d1 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) 7 1) :=
  closeBlock _ (.fork 712529 (.show3 0x4008000010000020000000080080000100000501a0040080d00000a004002000002d1 0x4008000010000020000000080080000100000301e00c0080f000002004002000002d1 0x4008000010000020000000080080000100000301e0040080f000002004002000002d1) (.show3 0x2080004269a2104a900010800198 0x2080004269a2104a900010800198 0x4008000010000020000000080080000100000301e0040080f000002004002000002d1)) rfl (by decide +kernel)
theorem rbf5d2 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5d3 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) 7 3) :=
  closeBlock _ (.fork 842323 (.show3 0x400800001000002000000008008000010000002090020080a80000a004002000002d1 0x20800002488210a2800010800198 0x20800002488210a2800010800198) (.show3 0x2080000248821022800010800198 0x2080000248821022800010800198 0x2080000248821022800010800198)) rfl (by decide +kernel)
theorem rbf5d4 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5d5 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5d6 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5d7 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5d8 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5d9 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) 7 9) :=
  closeBlock _ (.fork 971609 (.show3 0x8080004000200000a088084010a00400046800210 0x8080004000200000a088084010a00400046800210 0x8080004000200000a088084010a00400046800210) (.fork 1036889 (.show3 0x4008000010000020000000080080000100000301e0008080f00000c004002000002d1 0x4008000010000020000000080080000100000501a0088080d000004004002000002d1 0x4008000010000020000000080080000100000301e0008080f000004004002000002d1) (.show3 0x4008000010000020000000080080000100000301e0008080f00000c004002000002d1 0x4008000010000020000000080080000100000501a0088080d000004004002000002d1 0x4008000010000020000000080080000100000301e0008080f000004004002000002d1))) rfl (by decide +kernel)
theorem rbf5da : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) 7 10) :=
  closeBlock _ (.fork 839770 (.fork 708698 (.show3 0x2080018204921010600010000198 0x2080018204921010600010000198 0x2080018204921010600010000198) (.show3 0x2080008204821008200010000198 0x2080008204821008200010000198 0x2080008204821008200010000198)) (.fork 971098 (.show3 0x20800e8207a21023a00012800198 0x400080000001000000020000000000080008000000100000000081e307c600080f180000040000400081e303c600800f1800007c60040020000023e1 0x400080000001000000020000000000080008000000100000000081e307c600080f180000040000402081e303c600800f1800007c60040020000023e1) (.show3 0x400800001000002000000008008000010000008190120080c80000c004002000002d1 0x4008000010000020000000080080000100000081d00a0080e800004004002000002d1 0x4008000010000020000000080080000100000281d00a0080e800004004002000002d1))) rfl (by decide +kernel)
theorem rbf5db : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5dc : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5dd : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5de : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5df : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf5d : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 13) :=
  cases16 _ 7 (by decide) rbf5d0 rbf5d1 rbf5d2 rbf5d3 rbf5d4 rbf5d5 rbf5d6 rbf5d7 rbf5d8 rbf5d9 rbf5da rbf5db rbf5dc rbf5dd rbf5de rbf5df
theorem rbf5e : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 14) :=
  closeBlock _ (.show3 0x80800040002000c0e001080810c00400046800210 0x80800040002000c0e001080810c00400046800210 0x80800040002000c0e001080810c00400046800210) rfl (by decide +kernel)
theorem rbf5f : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) 3 15) :=
  closeBlock _ (.fork 915537 (.fork 915025 (.show3 0x800800000400000200000a00a00008080080100e800400802000080800800000080400046a822320 0x1008a210802100008000159 0x1088a210802100008000159) (.show3 0x2080004208821020900010000198 0x2080004208821020900010000198 0x2080004208821020900010000198)) (.fork 916049 (.show3 0x80800040002000a0a0a0080810400400046800210 0x80800040002000a0a0a0080810400400046800210 0x80800040002000a0a0a0080810400400046800210) (.show3 0x2080004248821022900010800198 0x2080004248821022900010800198 0x4008000010000020000000080080000100000a81500200801000012004002000002d1))) rfl (by decide +kernel)
theorem rbf5 : dead (revise (revise (revise (seed 4) 0 11) 4 15) 6 5) :=
  cases16 _ 3 (by decide) rbf50 rbf51 rbf52 rbf53 rbf54 rbf55 rbf56 rbf57 rbf58 rbf59 rbf5a rbf5b rbf5c rbf5d rbf5e rbf5f
theorem rbf6 : dead (revise (revise (revise (seed 4) 0 11) 4 15) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf7 : dead (revise (revise (revise (seed 4) 0 11) 4 15) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf80 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf81 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 1) :=
  closeBlock _ (.show3 0x80800040002000020008080810020400040000210 0x2080090404185010400010000198 0x80800040002000020008080810020400040000210) rfl (by decide +kernel)
theorem rbf82 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf83 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf84 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf85 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 5) :=
  closeBlock _ (.fork 759168 (.fork 234883 (.show3 0x2080004408611018600010000198 0x2080004408611018600010000198 0x2080004408611018600010000198) (.show3 0x2080018408611018600010000198 0x2080018408611018600010000198 0x2080018408611018600010000198)) (.fork 759171 (.show3 0x808000400020000880a8084810040400046800210 0x808000400020000880a8084810040400046800210 0x808000400020000880a8084810040400046800210) (.fork 824707 (.show3 0x2080018408611018600010000198 0x2080018408611018600010000198 0x2080018408611018600010000198) (.show3 0x2080018408611020600010000198 0x2080018408611020600010000198 0x2080018408611020600010000198)))) rfl (by decide +kernel)
theorem rbf86 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf87 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf88 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf890 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf891 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) 7 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf892 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf893 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf894 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf895 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf896 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf897 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) 7 7) :=
  closeBlock _ (.fork 649607 (.fork 321927 (.fork 190855 (.fork 125319 (.show3 0x2080090410491004400010000198 0x2080090410491004400010000198 0x4008000010000020000000080080000100000242003d00801000044004002000002d1) (.show3 0x2080090410491004400010000198 0x2080090410491004400010000198 0x4008000010000020000000080080000100000242003d0080100003d004002000002d1)) (.fork 256391 (.show3 0x8080004000200002100a080810010400040000210 0x2080090410491010400010000198 0x4008000010000020000000080080000100000242003d00801000000804002000002d1) (.show3 0x8080004000200002100a080810010400040000210 0x2080090410491010400010000198 0x4008000010000020000000080080000100000242003d00801000000804002000002d1))) (.fork 452999 (.fork 387463 (.show3 0x8080004000200002100a080810100400040000210 0x2080090410491008400010000198 0x4008000010000020000000080080000100000242003d00801000040004002000002d1) (.show3 0x2080090410491008400010000198 0x2080090410491008400010000198 0x4008000010000020000000080080000100000242003d00801000009004002000002d1)) (.fork 518535 (.show3 0x4008000010000020000000080080000100000040000500801000009004002000002d1 0x2080090410491090400010000198 0x4008000010000020000000080080000100000242003d00801000001004002000002d1) (.fork 584071 (.show3 0x4008000010000020000000080080000100000040000500801000009004002000002d1 0x2080090410491090400010000198 0x4008000010000020000000080080000100000242003d00801000001004002000002d1) (.show3 0x8080004000200002100a080810100400040000210 0x2080090410491010400010000198 0x4008000010000020000000080080000100000242003d00801000040004002000002d1))))) (.fork 932231 (.fork 780679 (.fork 715143 (.show3 0x2080090410491010400010000198 0x2080090410491010400010000198 0x4008000010000020000000080080000100000242003d0080100003d004002000002d1) (.show3 0x2080090410491010400010000198 0x2080090410491010400010000198 0x4008000010000020000000080080000100000242003d00801000002004002000002d1)) (.fork 846215 (.show3 0x2080090410491010400010000198 0x2080090410491010400010000198 0x4008000010000020000000080080000100000242003d00801000002004002000002d1) (.fork 911751 (.show3 0x8080004000200002100a080810100400040000210 0x2080090410491020400010000198 0x4008000010000020000000080080000100000242003d00801000000004002000002d1) (.show3 0x2080090410491020400010000198 0x2080090410491020400010000198 0x4008000010000020000000080080000100000242003d00801000094004002000002d1)))) (.fork 977287 (.fork 964999 (.show3 0x4008000010000020000000080080000100000042103d8080020000c004002000002d1 0x2080090410411090400010000198 0x8080004000200002140b080110080400040000210) (.show3 0x400800001000002000000008008000010000004020030080080000c004002000002d1 0x2080090410411090400010000198 0x80800040002000021806080410080400040000210)) (.fork 981383 (.show3 0x400800001000002000000008008000010000004000050080100000c004002000002d1 0x2080090410491090400010000198 0x4008000010000020000000080080000100000242003d00801000004004002000002d1) (.fork 1042823 (.show3 0x400800001000002000000008008000010000004000050080100000c004002000002d1 0x2080090410411090400010000198 0x4008000010000020000000080080000100000242003d00801000004004002000002d1) (.show3 0x2080090410491010400010000198 0x2080090410491010400010000198 0x4008000010000020000000080080000100000242003d00801000004004002000002d1)))))) rfl (by decide +kernel)
theorem rbf898 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf899 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf89a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf89b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf89c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf89d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf89e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) 7 14) :=
  closeBlock _ (.fork 469390 (.show3 0x4008000010000020000000080080000100000100000400800400009004002000002d1 0x80800040002000080008080210020400040000210 0x80800040002000080008080210020400040000210) (.show3 0x80800040002000080008080110020400040000210 0x80800040002000080008080110020400040000210 0x80800040002000080008080110020400040000210)) rfl (by decide +kernel)
theorem rbf89f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) 7 15) :=
  closeBlock _ (.fork 469391 (.show3 0x4008000010000020000000080080000100000100000400800400009004002000002d1 0x80800040002000080008080210020400040000210 0x80800040002000080008080210020400040000210) (.show3 0x80800040002000080008080110020400040000210 0x80800040002000080008080110020400040000210 0x80800040002000080008080110020400040000210)) rfl (by decide +kernel)
theorem rbf89 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 9) :=
  cases16 _ 7 (by decide) rbf890 rbf891 rbf892 rbf893 rbf894 rbf895 rbf896 rbf897 rbf898 rbf899 rbf89a rbf89b rbf89c rbf89d rbf89e rbf89f
theorem rbf8a : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf8b : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf8c : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf8d : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf8e : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf8f : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf8 : dead (revise (revise (revise (seed 4) 0 11) 4 15) 6 8) :=
  cases16 _ 5 (by decide) rbf80 rbf81 rbf82 rbf83 rbf84 rbf85 rbf86 rbf87 rbf88 rbf89 rbf8a rbf8b rbf8c rbf8d rbf8e rbf8f
theorem rbf900 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf901 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf902 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf903 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf904 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf905 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf906 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf907 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf908 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf909 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf90a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf90b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf90c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf90d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) 1 13) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000004028050080100000d004002000002d1 0x1000800000100000020000004000000800000100000000010004000000100a8074008004000001400400800000353 0x1000800000100000020000000002000800000100000020000004000000977ebff400800400033f400400806800352) rfl (by decide +kernel)
theorem rbf90e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf90f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf90 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 0) :=
  cases16 _ 1 (by decide) rbf900 rbf901 rbf902 rbf903 rbf904 rbf905 rbf906 rbf907 rbf908 rbf909 rbf90a rbf90b rbf90c rbf90d rbf90e rbf90f
theorem rbf910 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf911 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf912 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf913 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf914 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf915 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf916 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf917 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) 1 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf918 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) 1 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf919 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf91a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) 1 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf91b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf91c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf91d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) 1 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf91e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf91f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf91 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 1) :=
  cases16 _ 1 (by decide) rbf910 rbf911 rbf912 rbf913 rbf914 rbf915 rbf916 rbf917 rbf918 rbf919 rbf91a rbf91b rbf91c rbf91d rbf91e rbf91f
theorem rbf92 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf93 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf94 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 4) :=
  closeBlock _ (.fork 509074 (.show3 0x10b10462024600008000159 0x20800d840a611088600016800198 0x10b10462004600008000159) (.show3 0x80800040002000010108080410020400040000210 0x80800040002000010108080410020400040000210 0x4008000010000020000000080080000100000220440400800800001004002000002d1)) rfl (by decide +kernel)
theorem rbf950 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) 3 0) :=
  closeBlock _ (.fork 984467 (.show3 0x400800001000002000000008008000010000004028050080140000d004002000002d1 0x20800a040aa05022900016800198 0x2008000020004008800050002001a0040080a20040020081001000022a8) (.show3 0x208000c40830500c300010000198 0x208000c40830500c300010000198 0x808000400020000149a9084910080400040000210)) rfl (by decide +kernel)
theorem rbf951 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) 3 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf952 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) 3 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf953 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) 3 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf954 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) 3 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf955 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) 3 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf956 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) 3 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf957 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) 3 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf958 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) 3 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf959 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) 3 9) :=
  closeBlock _ (.fork 693648 (.show3 0x4008000010000020000000080080000100000021c4388080e200008804002000002d1 0x20800d840a611018600016800198 0x400800001000002000000008008000010000022144108080a200000804002000002d1) (.fork 824723 (.show3 0x808000400020000848a8084810040400040000210 0x808000400020000848a8084810040400040000210 0x808000400020000848a8084810040400040000210) (.show3 0x2080018408611020600010000198 0x2080018408611020600010000198 0x2080018408611020600010000198))) rfl (by decide +kernel)
theorem rbf95a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) 3 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf95b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) 3 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf95c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) 3 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf95d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) 3 13) :=
  closeBlock _ (.show3 0x80800040002000084828088810040400040000210 0x80800040002000084828088810040400040000210 0x80800040002000084828088810040400040000210) rfl (by decide +kernel)
theorem rbf95e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) 3 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf95f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) 3 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf95 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 5) :=
  cases16 _ 3 (by decide) rbf950 rbf951 rbf952 rbf953 rbf954 rbf955 rbf956 rbf957 rbf958 rbf959 rbf95a rbf95b rbf95c rbf95d rbf95e rbf95f
theorem rbf96 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 6) :=
  closeBlock _ (.show3 0x80800040002000010d02080d10020400040000210 0x80800040002000010d02080d10020400040000210 0x4008000010000020000000080080000100000220740100803a00001004002000002d1) rfl (by decide +kernel)
theorem rbf97 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 7) :=
  closeBlock _ (.fork 792474 (.fork 788378 (.show3 0x400800001000002000000008008000010000008198010080c40003b004002000002d1 0x4008000010000020000000080080000100000081d8090080e40003b004002000002d1 0x4008000010000020000000080080000100000281d8010080c40003b004002000002d1) (.show3 0x400800001000002000000008008000010000008030010080180000e004002000002d1 0x80800040002000040c02080c100c0400040000210 0x400800001000002000000008008000010000028070010080380000e004002000002d1)) (.fork 858008 (.show3 0x80800040002000042602082610180400040000210 0x4008000010000020000000080080000100000080d80900802c00004004002000002d1 0x4008000010000020000000080080000100000280580100802c00004004002000002d1) (.fork 858010 (.show3 0x4008000010000020000000080080000100000c4188010080c400039004002000002d1 0x4008000010000020000000080080000100000e41c8090080e400039004002000002d1 0x4008000010000020000000080080000100000a41480100808400031004002000002d1) (.show3 0x400800001000002000000008008000010000008198010080c400039004002000002d1 0x4008000010000020000000080080000100000081d8090080e400039004002000002d1 0x4008000010000020000000080080000100000281580100808400031004002000002d1)))) rfl (by decide +kernel)
theorem rbf98 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf990 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf991 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) 7 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf992 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) 7 2) :=
  closeBlock _ (.fork 506258 (.fork 493970 (.show3 0x80800040002000010303080110020400040000210 0x2080090410411090400010000198 0x4008000010000020000000080080000100000221cc3980800200001004002000002d1) (.show3 0x10a10842028400008000159 0x2080090410411090400010000198 0x10a10842008400008000159)) (.fork 518546 (.show3 0x80800040002000010707080410020400040000210 0x2080090410411090400010000198 0x4008000010000020000000080080000100000221dc3b80800800001004002000002d1) (.show3 0x80800040002000010b0b080810020400040000210 0x2080090410491090400010000198 0x4008000010000020000000080080000100000221ec3d80801000001004002000002d1))) rfl (by decide +kernel)
theorem rbf993 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf994 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) 7 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf995 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) 7 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf996 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf997 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) 7 7) :=
  closeBlock _ (.show3 0x400800001000002000000008008000010000004028050080140000c004002000002d1 0x2080090410405090400010000198 0x4008000010000020000000080080000100000241e83d0080f400004004002000002d1) rfl (by decide +kernel)
theorem rbf998 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf999 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf99a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf99b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf99c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf99d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf99e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf99f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) 7 15) :=
  closeBlock _ (.fork 469407 (.show3 0x4008000010000020000000080080000100000100200400800400009004002000002d1 0x80800040002000080808080210020400040000210 0x80800040002000080808080210020400040000210) (.show3 0x80800040002000080808080110020400040000210 0x80800040002000080808080110020400040000210 0x80800040002000080808080110020400040000210)) rfl (by decide +kernel)
theorem rbf99 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 9) :=
  cases16 _ 7 (by decide) rbf990 rbf991 rbf992 rbf993 rbf994 rbf995 rbf996 rbf997 rbf998 rbf999 rbf99a rbf99b rbf99c rbf99d rbf99e rbf99f
theorem rbf9a : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf9b : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf9c : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 12) :=
  closeBlock _ (.fork 470170 (.show3 0x4008000010000020000000080080000100000080100400800400009004002000002d1 0x80800040002000040408080210020400040000210 0x80800040002000040408080210020400040000210) (.show3 0x80800040002000040408080110020400040000210 0x80800040002000040408080110020400040000210 0x80800040002000040408080110020400040000210)) rfl (by decide +kernel)
theorem rbf9d : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 13) :=
  closeBlock _ (.fork 503186 (.show3 0x80800040002000010102080110020400040000210 0x80800040002000010102080110020400040000210 0x400800001000002000000008008000010000022144110080a200001004002000002d1) (.show3 0x80800040002000010502080410020400040000210 0x80800040002000010502080410020400040000210 0x4008000010000020000000080080000100000221541100800800001004002000002d1)) rfl (by decide +kernel)
theorem rbf9e : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 14) :=
  closeBlock _ (.fork 392849 (.show3 0x2080004418611008600010000198 0x2080004418611008600010000198 0x2080004418611008600010000198) (.show3 0x2080004408209008200010000198 0x2080004408209008200010000198 0x2080004408209008200010000198)) rfl (by decide +kernel)
theorem rbf9f : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) 5 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf9 : dead (revise (revise (revise (seed 4) 0 11) 4 15) 6 9) :=
  cases16 _ 5 (by decide) rbf90 rbf91 rbf92 rbf93 rbf94 rbf95 rbf96 rbf97 rbf98 rbf99 rbf9a rbf9b rbf9c rbf9d rbf9e rbf9f
theorem rbfa : dead (revise (revise (revise (seed 4) 0 11) 4 15) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfb : dead (revise (revise (revise (seed 4) 0 11) 4 15) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfc0 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfc1 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) 7 1) :=
  closeBlock _ (.show3 0x80800040002000090c01080810020400040000210 0x4008000010000020000000080080000100000320300880801000001004002000002d1 0x4008000010000020000000080080000100000320300080801000001004002000002d1) rfl (by decide +kernel)
theorem rbfc2 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfc3 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfc4 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) 7 4) :=
  closeBlock _ (.show3 0x80800040002000040801084110a00400040000210 0x80800040002000040801084110a00400040000210 0x80800040002000040801084110a00400040000210) rfl (by decide +kernel)
theorem rbfc5 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) 7 5) :=
  closeBlock _ (.show3 0x208000880c305008300010000198 0x208000880c305008300010000198 0x208000880c305008300010000198) rfl (by decide +kernel)
theorem rbfc6 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfc7 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) 7 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfc8 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) 7 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfc9 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) 7 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfca : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) 7 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfcb : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfcc : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfcd : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfce : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfcf : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfc : dead (revise (revise (revise (seed 4) 0 11) 4 15) 6 12) :=
  cases16 _ 7 (by decide) rbfc0 rbfc1 rbfc2 rbfc3 rbfc4 rbfc5 rbfc6 rbfc7 rbfc8 rbfc9 rbfca rbfcb rbfcc rbfcd rbfce rbfcf
theorem rbfd0 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd10 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) 1 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd11 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) 1 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd12 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) 1 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd13 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) 1 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd14 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) 1 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd15 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) 1 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd16 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) 1 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd17 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) 1 7) :=
  closeBlock _ (.show3 0x200800000040880010021000400004080802110200084210001028022a8 0x100a2214002100008000159 0x1008082000100400020000820001110400020100008200226b) rfl (by decide +kernel)
theorem rbfd18 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) 1 8) :=
  closeBlock _ (.fork 571345 (.fork 567249 (.show3 0x4008000010000020000000080080000100000e61c40100800200038804002000002d1 0x4008000010000020000000080080000100000e61840900800200030804002000002d1 0x4008000010000020000000080080000100000e61840100800200030804002000002d1) (.show3 0x40080000100000200000000800800001000004c118010080080002b004002000002d1 0x4008000010000020000000080080000100000ec1d8090080080003b004002000002d1 0x4008000010000020000000080080000100000ac1980100800800033004002000002d1)) (.fork 583633 (.show3 0x40080000100000200000000800800001000004c118010080080002b004002000002d1 0x4008000010000020000000080080000100000ec1d8090080080003b004002000002d1 0x4008000010000020000000080080000100000ac1980100800800033004002000002d1) (.show3 0x4008000010000020000000080080000100000d41a8010080100003d004002000002d1 0x4008000010000020000000080080000100000f41e8090080100003d004002000002d1 0x4008000010000020000000080080000100000f41e8010080100003d004002000002d1))) rfl (by decide +kernel)
theorem rbfd19 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) 1 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd1a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) 1 10) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000441a8010080100000a004002000002d1 0x80800040002000020a02080810040400040000210 0x80800040002000020a02080810040400040000210) rfl (by decide +kernel)
theorem rbfd1b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) 1 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd1c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) 1 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd1d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) 1 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd1e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) 1 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd1f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) 1 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd1 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 1) :=
  cases16 _ 1 (by decide) rbfd10 rbfd11 rbfd12 rbfd13 rbfd14 rbfd15 rbfd16 rbfd17 rbfd18 rbfd19 rbfd1a rbfd1b rbfd1c rbfd1d rbfd1e rbfd1f
theorem rbfd2 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd3 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd4 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 4) :=
  closeBlock _ (.show3 0x8080004000200004e101084110a00400046800210 0x8080004000200004e101084110a00400046800210 0x8080004000200004e101084110a00400046800210) rfl (by decide +kernel)
theorem rbfd50 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) 3 0) :=
  closeBlock _ (.fork 133845 (.show3 0x100080000010000002000000400000080000010000000001000400000407c00008008024000006800400806800353 0x10122230802100008000159 0x8080004000200020c004080810040400046800210) (.show3 0x4008000010000020000000080080000100000080100200801800008804002000002d1 0x4008000010000020000000080080000100000281d00a00801800000804002000002d1 0x20800088c4305086100012800198)) rfl (by decide +kernel)
theorem rbfd51 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) 3 1) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd52 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) 3 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd53 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) 3 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd54 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) 3 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd55 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) 3 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd56 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) 3 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd57 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) 3 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd58 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) 3 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd59 : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) 3 9) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd5a : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) 3 10) :=
  closeBlock _ (.show3 0x4008000010000020000000080080000100000481901200800800009004002000002d1 0x4008000010000020000000080080000100000281d00a00800800001004002000002d1 0x20800088072c1083000012800198) rfl (by decide +kernel)
theorem rbfd5b : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) 3 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd5c : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) 3 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd5d : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) 3 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd5e : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) 3 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd5f : dead (revise (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) 3 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd5 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 5) :=
  cases16 _ 3 (by decide) rbfd50 rbfd51 rbfd52 rbfd53 rbfd54 rbfd55 rbfd56 rbfd57 rbfd58 rbfd59 rbfd5a rbfd5b rbfd5c rbfd5d rbfd5e rbfd5f
theorem rbfd6 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd7 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 7) :=
  closeBlock _ (.fork 663255 (.fork 401111 (.show3 0x20800888ce30500a300012800198 0x4008000010000020000000080080000100000041d00a0080e80003a004002000002d1 0x4008000010000020000000080080000100000241900200800800002004002000002d1) (.show3 0x80800040002000020a08080810020400040000210 0x4008000010000020000000080080000100000041e80c00803000001004002000002d1 0x80800040002000020a08080810020400040000210)) (.fork 955095 (.show3 0x80800040002000020a08080810040400040000210 0x4008000010000020000000080080000100000041e80c00803000002004002000002d1 0x80800040002000020a08080810040400040000210) (.show3 0x4008000010000020000000080080000100000041e8008080340000c004002000002d1 0x80800040002000020a01080a10080400040000210 0x4008000010000020000000080080000100000241e80080803400004004002000002d1))) rfl (by decide +kernel)
theorem rbfd8 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 8) :=
  closeBlock _ (.show3 0x80800040002000070301080110020400040000210 0x4008000010000020000000080080000100000ee1cc0880800200001004002000002d1 0x4008000010000020000000080080000100000ee18c0080800200001004002000002d1) rfl (by decide +kernel)
theorem rbfd9 : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 9) :=
  closeBlock _ (.fork 714713 (.show3 0x80800040002000020a01080810020400040000210 0x4008000010000020000000080080000100000441a80880801000001004002000002d1 0x80800040002000020a01080810020400040000210) (.show3 0x400800001000002000000008008000010000010020010080100000a004002000002d1 0x80800040002000080802080810040400040000210 0x80800040002000080802080810040400040000210)) rfl (by decide +kernel)
theorem rbfda : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 10) :=
  closeBlock _ (.fork 360922 (.show3 0x8080004000200004c040080810240400046800210 0x8080004000200004c040080810240400046800210 0x8080004000200004c040080810240400046800210) (.show3 0x8080004000200004c04008c010a00400046800210 0x8080004000200004c04008c010a00400046800210 0x8080004000200004c04008c010a00400046800210)) rfl (by decide +kernel)
theorem rbfdb : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfdc : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfdd : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfde : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfdf : dead (revise (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) 7 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbfd : dead (revise (revise (revise (seed 4) 0 11) 4 15) 6 13) :=
  cases16 _ 7 (by decide) rbfd0 rbfd1 rbfd2 rbfd3 rbfd4 rbfd5 rbfd6 rbfd7 rbfd8 rbfd9 rbfda rbfdb rbfdc rbfdd rbfde rbfdf
theorem rbfe : dead (revise (revise (revise (seed 4) 0 11) 4 15) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbff : dead (revise (revise (revise (seed 4) 0 11) 4 15) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rbf : dead (revise (revise (seed 4) 0 11) 4 15) :=
  cases16 _ 6 (by decide) rbf0 rbf1 rbf2 rbf3 rbf4 rbf5 rbf6 rbf7 rbf8 rbf9 rbfa rbfb rbfc rbfd rbfe rbff
#print axioms rbf
end SmallRun.Regular
