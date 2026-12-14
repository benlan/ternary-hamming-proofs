import SpectralNine
namespace Nine
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4000

def bit (A : Set9) (i : Nat) (a : Fin 3) (y : T) := ind (A (place i a y))
def count (A : Set9) (i : Nat) (a : Fin 3) := sum (bit A i a) Y
def sq (a : Int) := (a-2187)*(a-2187)
def localScore (A : Set9) (i : Nat) := sum (fun a => sq (count A i a)) (sy 3)
def score (A : Set9) := sum (localScore A) (List.range 9).reverse

theorem nonneg (A : Set9) (i : Nat) (a : Fin 3) : 0 ≤ count A i a := by
  apply sumNonnegative; intro y _; unfold bit ind; split <;> decide

theorem size (A : Set9) (sa : balancedSize 9 1 A) : howMany X A = 6561 := by
  change 3 * howMany X A = 1*19683 at sa; omega

theorem counts (A : Set9) (sa : balancedSize 9 1 A) (i : Nat) (hi : i<9) :
    count A i 0 + count A i 1 + count A i 2 = 6561 := by
  have e := size A sa
  unfold howMany X at e
  rw [sliceSum 8 i (by omega)] at e
  change count A i 0 + (count A i 1 + (count A i 2 + 0)) = 6561 at e
  omega

theorem axial {n : Nat} (i : Nat) (hi : i≤n) (a b : Fin 3) (x y : T)
    (hx : x.length=n) (hy : y.length=n) :
    kernel (BinaryWalsh.oneAt (n+1) i) (place i a x) (place i b y) = one true a b := by
  induction i generalizing n x y with
  | zero => rw [BinaryWalsh.unitHead,place,place,kernel,zeroKernel x y hx hy,Int.mul_one]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases x with | nil => simp at hx | cons u x =>
        cases y with | nil => simp at hy | cons v y =>
          rw [BinaryWalsh.unitTail,place,place,kernel,ih (by omega) x y (by simpa using hx) (by simpa using hy)]
          simp [one]

theorem partAt (A : Set9) (sa : balancedSize 9 1 A) (i : Nat) (hi : i<9)
    (a : Fin 3) (x : T) (hx : x ∈ Y) :
    part 9 (U i) (mark 1 A) (place i a x) = 9*(count A i a-2187) := by
  have step (b : Fin 3) :
      sum (fun y=>kernel (U i) (place i a x) (place i b y)*mark 1 A (place i b y)) Y =
      one true a b * (3 * count A i b - 6561) := by
    have eq (y) (hy : y ∈ Y) : kernel (U i) (place i a x) (place i b y)*mark 1 A (place i b y) =
        one true a b * (3 * bit A i b y + (-1)) := by
      rw [axial i (show i≤8 by omega) a b x y ((wordMem _).mp hx) ((wordMem _).mp hy)]
      rfl
    rw [BinaryWalsh.sameSum _ _ _ eq,sum_scale,sum_add,sum_scale,constMass]
    change _ * (3*count A i b + 6561 * (-1)) = _
    congr 1
  unfold part
  rw [sliceSum 8 i (by omega),BinaryWalsh.sameSum _ _ _ (fun b _ => step b)]
  have h := counts A sa i hi
  have cases3 : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases cases3 with rfl|rfl|rfl <;>
    simp [sy,List.finRange_succ,sum,one] <;> omega

theorem axisEnergy (A : Set9) (sa : balancedSize 9 1 A) (i : Nat) (hi : i<9) :
    energy (mark 1 A) (U i) = 531441*localScore A i := by
  unfold energy inner localScore
  rw [sliceSum 8 i (by omega),←sum_scale]
  apply BinaryWalsh.sameSum; intro a _
  rw [BinaryWalsh.sameSum _ _ _ (fun x hx => congrArg (fun t : Int=>t*t) (partAt A sa i hi a x hx)),constMass]
  change 6561 * (9 * (count A i a - 2187) * (9 * (count A i a - 2187))) = _
  unfold sq; grind

theorem toScore (A : Set9) (sa : balancedSize 9 1 A) : first (mark 1 A) = 531441*score A := by
  unfold score; rw [firstEq,←sum_scale]
  apply BinaryWalsh.sameSum; intro i hi
  exact axisEnergy _ sa i (by simpa using hi)

theorem scoreFloor (A B : Set9) (sa : balancedSize 9 1 A) (sb : balancedSize 9 1 B)
    (cap : Cap A B) : 26208718 ≤ score A := by
  have e := lower A B sa sb cap
  rw [toScore A sa] at e
  omega
end Nine

