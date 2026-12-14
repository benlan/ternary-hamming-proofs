import Budget
namespace PairBound
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {q n k : Nat}


/-- Rigidity criterion for any regular reference set F with two load values.
The first numerical test caps the number of possible exceptions at one.
The second rules out even one by comparing the two exterior totals. -/
theorem rigidity {r : Nat} (F A B : W q→Bool) (H L C : Int)
    (sa : howMany (cube q (n+1)) F=howMany (cube q (n+1)) A)
    (sb : howMany (cube q (n+1)) F=howMany (cube q (n+1)) B)
    (shape : ∀x∈cube q (n+1),load (n+1) (r+1) F x = if F x then H else L)
    (cap : ∀x∈cube q (n+1),B x=false → load (n+1) (r+1) A x≤C)
    (adv : L≤H) (realistic : C≤V q (n+1) (r+1))
    (pair : holes (n+1) F A + (q:Int)*V q n r < 2*(H-C))
    (gap : C*howMany (cube q (n+1)) (fun x=> !(F x)) + (V q (n+1) (r+1)-C) <
      (V q (n+1) (r+1)-H)*howMany (cube q (n+1)) F + (H-L)*(H-C)) :
    (∀x∈cube q (n+1), B x=F x) ∧
    (V q (n+1) (r+1)-H)*howMany (cube q (n+1)) F + (H-L)*holes (n+1) F A ≤
      C*howMany (cube q (n+1)) (fun x=> !(F x)) := by
  have inside (x) (hx : x∈cube q (n+1)) (fx : F x=true) :
      load (n+1) (r+1) F x=H := by rw [shape x hx,fx];rfl
  have one := atMostOne F A B H C inside cap pair
  have h := budget F A B H L C sa sb shape cap
  have maxOne := Int.mul_le_mul_of_nonneg_left one (show 0≤V q (n+1) (r+1)-C by omega)
  rw [Int.mul_one] at maxOne
  have few : holes (n+1) F A < H-C := by
    by_cases enough : H-C ≤ holes (n+1) F A
    · have := Int.mul_le_mul_of_nonneg_left enough (show 0≤H-L by omega)
      omega
    · omega
  have incl (x) (hx : x∈cube q (n+1)) : ind (F x) ≤ ind (B x) := by
    cases fx:F x <;> cases bx:B x <;> try decide
    have lo := single (n:=n+1) (k:=r+1) F A x
    rw [inside x hx fx] at lo
    have := cap x hx bx
    omega
  have eq (x) (hx : x∈cube q (n+1)) : B x=F x := by
    have e := BinaryWalsh.equalTerms _ _ _ incl sb x hx
    cases fx:F x <;> cases bx:B x <;> simp [fx,bx,ind] at e ⊢
  have zero : holes (n+1) F B=0 := by
    have e (x) (hx : x∈cube q (n+1)) : ind (F x && !(B x)) = 0 := by
      rw [eq x hx];cases F x <;> decide
    unfold holes howMany;rw [BinaryWalsh.sameSum _ _ _ e,constMass,Int.mul_zero]
  rw [zero,Int.mul_zero,Int.add_zero] at h
  exact ⟨eq,h⟩
#print axioms rigidity
end PairBound

