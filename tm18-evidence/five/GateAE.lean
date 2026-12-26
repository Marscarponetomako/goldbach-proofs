import RegularGate
namespace SmallRun.Regular
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
theorem rae0 : dead (revise (revise (revise (seed 4) 0 10) 4 14) 6 0) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rae1 : dead (revise (revise (revise (seed 4) 0 10) 4 14) 6 1) :=
  closeBlock _ (.fork 900885 (.show3 0x800800000400000200000020f00080008900100900004020080080008008000e200040046e822320 0x800800000400000200000002faa008008faa100faa004020faa080008faa000faa0040046e802320 0x800800000400000200000020f00080008900100900004020080080008008000e200040046e822320) (.fork 913175 (.show3 0x4008000010000020000000080080000100000100a0040080080002c004002000002d1 0x4008000010000020000000080080000100000301e00c0080080003c004002000002d1 0x20800081ab1a9023100016800198) (.show3 0x4008000010000020000000080080000100000040a8040080100002d004002000002d1 0x4008000010000020000000080080000100000041680c00801000015004002000002d1 0x80800040002000020a080808100a0400040000210))) rfl (by decide +kernel)
theorem rae2 : dead (revise (revise (revise (seed 4) 0 10) 4 14) 6 2) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rae3 : dead (revise (revise (revise (seed 4) 0 10) 4 14) 6 3) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rae4 : dead (revise (revise (revise (seed 4) 0 10) 4 14) 6 4) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rae5 : dead (revise (revise (revise (seed 4) 0 10) 4 14) 6 5) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rae6 : dead (revise (revise (revise (seed 4) 0 10) 4 14) 6 6) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rae7 : dead (revise (revise (revise (seed 4) 0 10) 4 14) 6 7) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rae8 : dead (revise (revise (revise (seed 4) 0 10) 4 14) 6 8) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rae9 : dead (revise (revise (revise (seed 4) 0 10) 4 14) 6 9) :=
  closeBlock _ (.fork 469151 (.fork 424351 (.show3 0x4008000010000020000000080080000100000100200400800400009004002000002d1 0x80800040002000080808080210020400040000210 0x80800040002000080808080210020400040000210) (.show3 0x4008000010000020000000080080000100000100200400800400009004002000002d1 0x80800040002000080808080210020400040000210 0x80800040002000080808080210020400040000210)) (.fork 469407 (.show3 0x80800040002000080808080110020400040000210 0x80800040002000080808080110020400040000210 0x80800040002000080808080110020400040000210) (.fork 530335 (.show3 0x80800040002000080808080110020400040000210 0x80800040002000080808080110020400040000210 0x80800040002000080808080110020400040000210) (.show3 0x4008000010000020000000080080000100000101a8010080d40003d004002000002d1 0x4008000010000020000000080080000100000101e8090080f40003d004002000002d1 0x4008000010000020000000080080000100000301e8010080f40003d004002000002d1)))) rfl (by decide +kernel)
theorem raea : dead (revise (revise (revise (seed 4) 0 10) 4 14) 6 10) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem raeb : dead (revise (revise (revise (seed 4) 0 10) 4 14) 6 11) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem raec : dead (revise (revise (revise (seed 4) 0 10) 4 14) 6 12) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem raed : dead (revise (revise (revise (seed 4) 0 10) 4 14) 6 13) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem raee : dead (revise (revise (revise (seed 4) 0 10) 4 14) 6 14) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem raef : dead (revise (revise (revise (seed 4) 0 10) 4 14) 6 15) :=
  closeBlock _ .no rfl (by decide +kernel)
theorem rae : dead (revise (revise (seed 4) 0 10) 4 14) :=
  cases16 _ 6 (by decide) rae0 rae1 rae2 rae3 rae4 rae5 rae6 rae7 rae8 rae9 raea raeb raec raed raee raef
#print axioms rae
end SmallRun.Regular
