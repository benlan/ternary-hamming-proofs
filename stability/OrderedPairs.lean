import QFaces
namespace OrderedPairs
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {α β : Type}

/-- The contribution of a single test to distinguishing x from y. -/
def sep (K : α→β→Bool) (x y : α) (z : β) : Int :=
  ind (K x z) * (1-ind (K y z))

theorem column (T : List α) (K : α→β→Bool) (z : β) :
    4 * sum (fun x=>sum (fun y=>sep K x y z) T) T ≤ (T.length:Int)*T.length := by
  let m := sum (fun x=>ind (K x z)) T
  have c : sum (fun y=>1-ind (K y z)) T = (T.length:Int)-m := by
    simp only [Int.sub_eq_add_neg,sum_add,sum_const,BinaryWalsh.sumNeg,m,Int.mul_one]
  have point (x) : sum (fun y=>sep K x y z) T = ((T.length:Int)-m)*ind (K x z) := by
    unfold sep;rw [sum_scale,c,Int.mul_comm]
  rw [BinaryWalsh.sameSum _ _ _ (fun x _=>point x),sum_scale]
  change 4*(((T.length:Int)-m)*m) ≤ _
  have := BinaryWalsh.sq_nonneg (2*m-(T.length:Int))
  grind

theorem reorder (T : List α) (H : List β) (K : α→β→Bool) :
    sum (fun x=>sum (fun y=>sum (sep K x y) H) T) T =
      sum (fun z=>sum (fun x=>sum (fun y=>sep K x y z) T) T) H := by
  rw [swap_sum H T (fun z x=>sum (fun y=>sep K x y z) T)]
  apply BinaryWalsh.sameSum; intro x _
  exact swap_sum T H (sep K x)

/-- Each ordered pair of distinct rows can be separated by at least d
columns only when the number of columns obeys this inequality. -/
theorem bound [DecidableEq α] (T : List α) (H : List β) (K : α→β→Bool)
    (d : Int) (nd : T.Nodup)
    (minSep : ∀x∈T,∀y∈T,x≠y → d ≤ sum (sep K x y) H) :
    4*d*T.length*((T.length:Int)-1) ≤ (H.length:Int)*T.length*T.length := by
  have row (x) (hx : x∈T) : d*((T.length:Int)-1) ≤
      sum (fun y=>sum (sep K x y) H) T := by
    have step (y) (hy : y∈T) :
        d+(if y=x then -d else 0) ≤ sum (sep K x y) H := by
      by_cases e : y=x
      · subst y; simp only [ite_true,Int.add_right_neg]
        apply sumNonnegative; intro z _
        unfold sep; cases K x z <;> decide
      · simpa [e] using minSep x hx y hy (Ne.symm e)
    have h := sum_le _ _ _ step
    rw [sum_add,sum_const,BinaryWalsh.sumDelta T nd x hx] at h
    rw [show d*((T.length:Int)-1)=(T.length:Int)*d + -d by grind]
    exact h
  have lo := sum_le T (fun _=>d*((T.length:Int)-1)) _ row
  rw [sum_const,reorder] at lo
  have hi := sum_le H _ (fun _=>(T.length:Int)*T.length) (fun z _=>column T K z)
  rw [sum_scale,sum_const] at hi
  have h := Int.mul_le_mul_of_nonneg_left lo (show (0:Int)≤4 by decide)
  have result := Int.le_trans h hi
  rw [show 4*d*T.length*((T.length:Int)-1)=4*((T.length:Int)*(d*((T.length:Int)-1))) by grind,
      Int.mul_assoc (H.length:Int)]
  exact result
#print axioms bound
end OrderedPairs

