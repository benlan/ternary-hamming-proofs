import QFaces
namespace Incidence
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {α β : Type}

theorem mulRight (L : List α) (g : α→Int) (c : Int) :
    sum (fun x=>g x*c) L=sum g L*c := by
  rw [BinaryWalsh.sameSum _ _ _ (fun x _=>Int.mul_comm (g x) c),sum_scale,Int.mul_comm]

theorem cauchy (L : List α) (g : α→Int) :
    sum g L * sum g L ≤ (L.length:Int)*sum (fun x=>g x*g x) L := by
  have p (x : α) : 2*(g x * sum g L) ≤ (L.length:Int)*(g x*g x)+sum (fun y=>g y*g y) L := by
    have h := sum_le L (fun y=>2*(g x*g y)) (fun y=>g x*g x + g y*g y)
      (fun y _=>by have := BinaryWalsh.sq_nonneg (g x-g y);grind)
    rw [sum_scale,sum_scale,sum_add,sum_const] at h
    exact h
  have h := sum_le L _ _ (fun x _=>p x)
  rw [sum_scale,mulRight,sum_add,sum_scale,sum_const] at h
  omega

theorem squareSum (L : List α) (g : α→Int) :
    sum (fun x=>sum (fun y=>g x*g y) L) L=sum g L*sum g L := by
  rw [BinaryWalsh.sameSum _ _ _ (fun x _=>sum_scale L (g x) g),mulRight]

/-- If every row has many incidences and the sum of overlaps per row
is bounded, the column count constrains the number of rows. -/
theorem overlapBudget (E : List α) (H : List β) (K : α→β→Int) (b u : Int)
    (pos : 0<(E.length:Int)) (nb : 0≤b)
    (row : ∀x∈E,b ≤ sum (K x) H)
    (shared : ∀x∈E,sum (fun y=>sum (fun z=>K x z*K y z) H) E ≤ u) :
    b*b*E.length ≤ (H.length:Int)*u := by
  let m := fun z=>sum (fun x=>K x z) E
  have h := sum_le E (fun _=>b) _ row
  rw [sum_const,swap_sum] at h
  change (E.length:Int)*b ≤ sum m H at h
  have total := sum_le E _ (fun _=>u) shared
  rw [sum_const] at total
  have m2 : sum (fun z=>m z*m z) H ≤ (E.length:Int)*u := by
    unfold m
    rw [BinaryWalsh.sameSum _ _ _ (fun z _=>(squareSum E (fun x=>K x z)).symm),swap_sum]
    refine Int.le_trans ?_ total
    apply sum_le;intro x _
    exact Int.le_of_eq (swap_sum H E (fun z y=>K x z*K y z))
  have low := Int.mul_nonneg (Int.le_of_lt pos) nb
  have p := Int.mul_le_mul_of_nonneg_left h low
  have q := Int.mul_le_mul_of_nonneg_right h (Int.le_trans low h)
  have r := cauchy H m
  have v := Int.mul_le_mul_of_nonneg_left m2 (show 0≤(H.length:Int) by omega)
  have calc1 := Int.le_trans p (Int.le_trans q (Int.le_trans r v))
  have t : (E.length:Int)*(b*b*E.length) ≤ (E.length:Int)*((H.length:Int)*u) := by
    calc
      _ = ((E.length:Int)*b)*((E.length:Int)*b) := by ac_rfl
      _ ≤ _ := calc1
      _ = _ := by ac_rfl
  exact Int.le_of_mul_le_mul_left t pos

#print axioms overlapBudget
end Incidence

