import Bounds
import RegularLower
import Complete4

namespace StateRange
set_option autoImplicit false

/-- No four-state (or smaller) binary machine satisfies these exact
    milestones, even when the head may move between milestones. -/
theorem lowerFive {n : ℕ} (w : Solves n) : 5 ≤ n := by
  obtain ⟨a,_,M,s,f,ne,h,p,u,t⟩ := w
  exact SmallRun.Regular.lift SmallRun.Regular.complete4
    (s:=s) (f:=f) (M:=M) (a:=a) ⟨ne,p,u,t⟩ h

theorem noFour : ¬ Solves 4 := fun w => (by decide : ¬ 5 ≤ 4) (lowerFive w)

theorem boundsFive : 5 ≤ minimum ∧ minimum ≤ 19 := ⟨lowerFive realizes,bounds.2⟩

#print axioms lowerFive
#print axioms noFour
#print axioms boundsFive
end StateRange
