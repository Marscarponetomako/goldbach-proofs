import GateTrivial
import Gate83
import Gate8C
import Gate8D
import Gate8E
import Gate8F
import Gate92
import Gate93
import Gate96
import Gate97
import Gate9A
import Gate9B
import Gate9C
import Gate9D
import Gate9E
import Gate9F
import GateA1
import GateAC
import GateAD
import GateAE
import GateAF
import GateB0
import GateB1
import GateB4
import GateB5
import GateB8
import GateB9
import GateBC
import GateBD
import GateBE
import GateBF
namespace SmallRun.Regular
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
theorem r8 : dead (revise (seed 4) 0 8) :=
  cases16 _ 4 (by decide) r80 r81 r82 r83 r84 r85 r86 r87 r88 r89 r8a r8b r8c r8d r8e r8f
theorem r9 : dead (revise (seed 4) 0 9) :=
  cases16 _ 4 (by decide) r90 r91 r92 r93 r94 r95 r96 r97 r98 r99 r9a r9b r9c r9d r9e r9f
theorem ra : dead (revise (seed 4) 0 10) :=
  cases16 _ 4 (by decide) ra0 ra1 ra2 ra3 ra4 ra5 ra6 ra7 ra8 ra9 raa rab rac rad rae raf
theorem rb : dead (revise (seed 4) 0 11) :=
  cases16 _ 4 (by decide) rb0 rb1 rb2 rb3 rb4 rb5 rb6 rb7 rb8 rb9 rba rbb rbc rbd rbe rbf
theorem complete4 (U : Table) (h : Hope U) (u : U 0 < 12) : False := by
  have co : agrees 4 U (seed 4) := by
    intro i hi
    by_cases e : i=2
    · subst i;simp [seed,h.stop]
    simp [seed,e] at hi
  have w : dead (revise (seed 4) 0 (U 0)) := by
    interval_cases (U 0)
    all_goals first | exact r8 | exact r9 | exact ra | exact rb | exact closeBlock _ .no rfl (by decide +kernel)
  exact w U h (patch co _)
#print axioms complete4
end SmallRun.Regular
