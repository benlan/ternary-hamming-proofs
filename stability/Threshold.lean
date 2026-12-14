import Boundary
import GeneralLoad
import Supplies

namespace Boundary
open QCube
set_option autoImplicit false
set_option maxHeartbeats 6000000

/-- There are counterexamples in every dimension strictly above ten as well.
The construction extends a seed by tripling its size every five positions. -/
theorem failsBeyond (n : Nat) (h : 11 ≤ n) : ¬Rigid n := by
  cases n with
  | zero=>omega
  | succ n=>
    obtain ⟨L,good,len⟩ := Family.exactSupply n (by omega)
    intro rigid
    exact Family.notFace n (by omega)
      (rigid (Family.demands n L) (Family.exempt n) (Family.aBalance good len)
        (Family.bBalance n) (Family.exterior good))

/-- In lengths n ≥ 6, two arbitrary ternary sets of density one third,
with radius-two load at most 2n everywhere outside the second set,
force the second set to be a coordinate face exactly for n ≤ 9. -/
theorem threshold (n : Nat) (lo : 6 ≤ n) : Rigid n ↔ n ≤ 9 := by
  by_cases hi : n≤10
  · rw [sixThroughTen n lo hi];omega
  · exact ⟨fun r=>False.elim (failsBeyond n (by omega) r),fun h=>by omega⟩

#print axioms threshold
end Boundary
