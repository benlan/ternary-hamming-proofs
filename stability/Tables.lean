import Radial
namespace Nine
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4000

set_option maxHeartbeats 16000000
def mask (d : Nat) : Int := if d<3 then 1 else 0
def extra : Nat→Int
  | 0=>117
  | 1=>33
  | 2=>21
  | _=>0
def weight : Nat→Int
  | 4=>4
  | 5=>1
  | 6=>1
  | 7=>3
  | 8=>2
  | _=>0

theorem checkOverlap : ∀d : Fin 9, radial mask 8 d.val 3 0 ≤ 12+extra d.val := by
  decide +kernel

theorem checkWeight : ∀d : Fin 9,
    (if 2≤d.val then (240:Int) else 0) ≤
      radial weight 8 d.val 3 0 + radial weight 8 d.val 2 0 ∧
    2*radial weight 8 d.val 2 0 ≤ (if 3≤d.val then (136:Int) else 0) ∧
    0≤weight d.val ∧ weight d.val≤4 := by
  decide +kernel

theorem extraTotal : radial extra 8 0 9 0 = 2997 := by decide +kernel
theorem weightTotal : radial weight 8 0 9 0 = 11648 := by decide +kernel

theorem radialTotal (w : Nat→Int) (y : T) (hy : y∈Y) :
    sum (fun z=>w (gap y z)) Y = radial w 8 0 9 0 := by
  have zero (u : T) : gap u u=0 := by
    induction u with | nil=> rfl | cons a u ih => simp [gap,ih]
  have d := radialBall w y y hy hy 9
  rw [zero] at d
  refine Eq.trans ?_ d
  unfold ball;apply BinaryWalsh.sameSum; intro z hz
  have v := gapLe y z ((wordMem _).mp hy) ((wordMem _).mp hz)
  simp [entry,show gap y z < 9 by omega]

theorem positiveExtra (d : Nat) : 0≤extra d := by
  unfold extra;split <;> decide
#print axioms checkWeight
#print axioms checkOverlap
end Nine

