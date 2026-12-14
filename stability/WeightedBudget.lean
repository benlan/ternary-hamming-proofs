import WeightLayers
import InsideFace
namespace Nine
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4000
open PairBound

def paid (w : T→Int) (A : Set9) := sum (fun x=>w x * load 9 3 A x) X

theorem payment (w : T→Int) (A : Set9) :
    paid w A = sum (fun y=>ind (A y)*ball 9 3 w y) X := by
  unfold paid load howMany ball
  rw [BinaryWalsh.sameSum _ _ _ (fun x _=>(sum_scale X (w x)
    (fun y=>ind (decide (gap x y<3) && A y))).symm),swap_sum]
  apply BinaryWalsh.sameSum;intro y _
  rw [←sum_scale]; apply BinaryWalsh.sameSum;intro x _
  by_cases e : gap x y<3 <;> cases b : A y <;> simp [entry,ind,gapSym y x,e]

theorem signed (A F : Set9) (w : T→Int) (e y : T)
    (dual : if F y then ball 9 3 w y ≤ 240*(1-entry 3 e y)
      else 240*(1-entry 3 e y) ≤ ball 9 3 w y) :
    240*((ind (A y) + -ind (F y)) +
      (ind (decide (gap e y<3) && F y) + -ind (decide (gap e y<3) && A y))) ≤
      ind (A y)*ball 9 3 w y + -(ind (F y)*ball 9 3 w y) := by
  by_cases g : gap e y<3 <;> cases fy : F y <;> cases ay : A y <;>
    simp [entry,ind,g,fy] at dual ⊢ <;> omega

/-- Transpose the radial certificate once. This accounts for holes and
new demands in a single signed inequality, using equality of sizes. -/
theorem paidLower (A : Set9) (sa : balancedSize 9 1 A) (i : Nat) (hi : i<9)
    (a : Fin 3) (e : T) (he : e∈X) (fe : face i a e=true)
    (low : load 9 3 A e ≤ 18) :
    26640 ≤ paid (price (face i a) e) A - paid (price (face i a) e) (face i a) := by
  let F := face i a
  let w := price F e
  have p := sum_le X _ _ (fun y hy=>signed A F w e y (dualPoint i hi a e y he fe hy))
  rw [sum_scale,sum_add,sum_add,sum_add,BinaryWalsh.sumNeg,BinaryWalsh.sumNeg,
    sum_add,BinaryWalsh.sumNeg,←payment,←payment] at p
  change 240*((howMany X A + -howMany X F)+(load 9 3 F e + -load 9 3 A e)) ≤
    paid w A + -paid w F at p
  have sf : howMany X F=6561 := faceSize9 i hi a
  have lf : load 9 3 F e=129 := by unfold F;rw [faceHits i hi a e he,fe];rfl
  rw [sf,lf,size A sa] at p
  change 26640 ≤ paid w A-paid w F
  omega

theorem paidUpper (A B : Set9) (cap : Cap A B) (i : Nat) (hi : i<9)
    (a : Fin 3) (e : T) (he : e∈X) (fe : face i a e=true) :
    paid (price (face i a) e) A - paid (price (face i a) e) (face i a) ≤
      23296 + 580 * holes 9 B (face i a) := by
  let F := face i a
  let w := price F e
  have step (x) (hx : x∈X) : w x*load 9 3 A x + -(w x*load 9 3 F x) ≤
      w x + 580*ind (B x && !(F x)) := by
    obtain ⟨p,q⟩ := priceRange F e x he hx
    change 0≤w x at p
    change w x≤4 at q
    cases fx : F x with
    | true =>
      have z : w x=0 := by simp [w,price,fx]
      simp [z,ind]
    | false =>
      have lf : load 9 3 F x=17 := by
        have ef : face i a x=false := fx
        unfold F;rw [faceHits i hi a x hx,ef];rfl
      rw [lf]
      cases b : B x with
      | true =>
        have full : load 9 3 A x ≤ 163 := maximum (k:=3) A x hx
        have := Int.mul_le_mul_of_nonneg_left full p
        simp [ind];omega
      | false =>
        have := Int.mul_le_mul_of_nonneg_left (cap x hx b) p
        simp [ind];omega
  have h := sum_le X _ _ step
  rw [sum_add,BinaryWalsh.sumNeg,sum_add,sum_scale] at h
  change paid w A + -paid w F ≤ sum w X+580*holes 9 B F at h
  have total : sum w X=23296 := priceTotal i hi a e he fe
  rw [total] at h
  change paid w A - paid w F ≤ 23296 + 580*holes 9 B F
  omega

theorem needSix (A B : Set9) (sa : balancedSize 9 1 A) (sb : balancedSize 9 1 B)
    (cap : Cap A B) (i : Nat) (hi : i<9) (a : Fin 3) (e : T) (he : e∈X)
    (fe : face i a e=true) (be : B e=false) : 6 ≤ holes 9 (face i a) B := by
  have lo := paidLower A sa i hi a e he fe (cap e he be)
  have up := paidUpper A B cap i hi a e he fe
  rw [←exchange (face i a) B ((faceSize9 i hi a).trans (size B sb).symm)] at up
  omega
#print axioms needSix
end Nine

