import Defects
namespace PairBound
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {q n k : Nat}


def incidents (n k : Nat) (P A : W q→Bool) :=
  sum (fun x=>ind (P x)*load n k A x) (cube q n)

theorem transpose (P A : W q→Bool) :
    incidents n k P A = incidents n k A P := by
  unfold incidents load howMany
  rw [BinaryWalsh.sameSum _ _ _ (fun x _=>(sum_scale (cube q n) (ind (P x))
    (fun y=>ind (decide (gap x y < k) && A y))).symm),swap_sum]
  apply BinaryWalsh.sameSum;intro y _
  rw [←sum_scale];apply BinaryWalsh.sameSum;intro x _
  simp only [gapSym y x]
  cases decide (gap x y<k) <;> cases A y <;> cases P x <;> decide

theorem complement (F : W q→Bool) (x) (hx : x∈cube q n) :
    load n k (fun y=> !(F y)) x + load n k F x = V q n k := by
  unfold load howMany; rw [←sum_add,←zeroEig,←rowMass n k x hx]
  apply BinaryWalsh.sameSum;intro y _
  by_cases f : gap x y<k <;> cases a:F y <;> simp [entry,ind,f,a]

theorem maximum (A : W q→Bool) (x) (hx : x∈cube q n) : load n k A x ≤ V q n k := by
  unfold load howMany;rw [←zeroEig,←rowMass n k x hx]
  apply sum_le;intro y _
  by_cases f : gap x y<k <;> cases a:A y <;> simp [entry,ind,f,a]

theorem exterior (F A : W q→Bool) (H L : Int)
    (shape : ∀x∈cube q n, load n k F x = if F x then H else L) :
    incidents n k (fun x=> !(F x)) A =
      (V q n k-H)*howMany (cube q n) A + (H-L)*holes n A F := by
  rw [transpose]
  have p (x) (hx : x∈cube q n) : ind (A x)*load n k (fun y=> !(F y)) x =
      (V q n k-H)*ind (A x)+(H-L)*ind (A x && !(F x)) := by
    have h := complement (k:=k) F x hx
    rw [shape x hx] at h
    cases af:A x <;> cases ff:F x <;> simp [ind,ff] at h ⊢ <;> omega
  unfold incidents
  rw [BinaryWalsh.sameSum _ _ _ p,sum_add,sum_scale,sum_scale];rfl

theorem capacity (F A B : W q→Bool) (C : Int)
    (cap : ∀x∈cube q n, B x=false → load n k A x≤C) :
    incidents n k (fun x=> !(F x)) A ≤
      C*howMany (cube q n) (fun x=> !(F x)) + (V q n k-C)*holes n B F := by
  have p (x) (hx : x∈cube q n) : ind (!(F x))*load n k A x ≤
      C*ind (!(F x))+(V q n k-C)*ind (B x && !(F x)) := by
    cases ff:F x <;> cases b:B x <;> simp [ind]
    · exact cap x hx b
    · have := maximum (k:=k) A x hx; omega
  have h := sum_le _ _ _ p
  rw [sum_add,sum_scale,sum_scale] at h
  exact h

/-- Each exchanged demand increases exterior load by H-L. Each exemption
moved outside F can absorb at most V-C more hits. -/
theorem budget (F A B : W q→Bool) (H L C : Int)
    (sa : howMany (cube q n) F=howMany (cube q n) A)
    (sb : howMany (cube q n) F=howMany (cube q n) B)
    (shape : ∀x∈cube q n, load n k F x = if F x then H else L)
    (cap : ∀x∈cube q n, B x=false → load n k A x≤C) :
    (V q n k-H)*howMany (cube q n) F + (H-L)*holes n F A ≤
      C*howMany (cube q n) (fun x=> !(F x)) + (V q n k-C)*holes n F B := by
  have h := capacity F A B C cap
  rw [exterior F A H L shape,←sa,←exchange F A sa,←exchange F B sb] at h
  exact h
#print axioms budget
end PairBound

