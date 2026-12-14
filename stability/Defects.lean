import Overlap
namespace PairBound
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {q n k : Nat}

def holes (n : Nat) (F A : W q→Bool) := howMany (cube q n) (fun x=>F x && !(A x))

theorem exchange (F A : W q→Bool) (eq : howMany (cube q n) F=howMany (cube q n) A) :
    holes n F A=holes n A F := by
  have point (x) : ind (F x && !(A x)) + ind (A x) = ind (A x && !(F x)) + ind (F x) := by
    cases F x <;> cases A x <;> decide
  have h := BinaryWalsh.sameSum (cube q n) _ _ (fun x _=>point x)
  rw [sum_add,sum_add] at h
  change holes n F A + howMany (cube q n) A = holes n A F + howMany (cube q n) F at h
  rw [eq] at h
  omega

theorem single (F A : W q→Bool) (x : W q) :
    load n k F x ≤ load n k A x + holes n F A := by
  unfold load holes howMany; rw [←sum_add]; apply sum_le
  intro z _
  dsimp only
  cases decide (gap x z < k) <;> cases F z <;> cases A z <;> decide

theorem unionBound (F A : W q→Bool) (x y : W q) :
    load n k F x + load n k F y ≤
      load n k A x + load n k A y + holes n F A + common n k x y := by
  unfold load holes howMany common;rw [←sum_add,←sum_add,←sum_add,←sum_add]
  apply sum_le;intro z _
  by_cases e : gap x z < k <;> by_cases h : gap y z < k <;>
    cases f:F z <;> cases a:A z <;> simp [e,h,f,a,ind,entry]

/-- Two distinct low-load points inside a reference set certify a
minimum number of missing demands. Works for any alphabet and radius. -/
theorem twoCenters {r : Nat} (F A : W q→Bool) (x y : W q)
    (hx : x∈cube q (n+1)) (hy : y∈cube q (n+1)) (ne : x≠y) :
    load (n+1) (r+1) F x + load (n+1) (r+1) F y ≤
    load (n+1) (r+1) A x + load (n+1) (r+1) A y + holes (n+1) F A + (q:Int)*V q n r := by
  have u := unionBound (n:=n+1) (k:=r+1) F A x y
  have v := intersection r x y hx hy ne
  omega

/-- Few missing demands leave room for at most one exceptional center. -/
theorem atMostOne {r : Nat} (F A B : W q→Bool) (H C : Int)
    (inside : ∀x∈cube q (n+1),F x=true → load (n+1) (r+1) F x=H)
    (cap : ∀x∈cube q (n+1),B x=false → load (n+1) (r+1) A x≤C)
    (few : holes (n+1) F A + (q:Int)*V q n r < 2*(H-C)) :
    holes (n+1) F B ≤ 1 := by
  by_cases ex : ∃x∈cube q (n+1),F x=true ∧ B x=false
  · obtain ⟨x,hx,fx,bx⟩ := ex
    have p (y) (hy : y∈cube q (n+1)) : ind (F y && !(B y)) ≤ (if y=x then 1 else 0) := by
      by_cases eq : y=x
      · subst y; simp [fx,bx,ind]
      · simp only [eq,ite_false]
        cases fy:F y <;> cases byy:B y <;> try decide
        have h := twoCenters (r:=r) F A y x hy hx eq
        rw [inside x hx fx,inside y hy fy] at h
        have := cap y hy byy
        have := cap x hx bx
        omega
    have h := sum_le _ _ _ p
    rw [BinaryWalsh.sumDelta _ (cubeUnique _ _) _ hx] at h
    exact h
  · have p (x) (hx : x∈cube q (n+1)) : ind (F x && !(B x)) = 0 := by
      cases fx:F x <;> cases bx:B x <;> try decide
      exact False.elim (ex ⟨x,hx,fx,bx⟩)
    unfold holes howMany;rw [BinaryWalsh.sameSum _ _ _ p,constMass,Int.mul_zero];decide
#print axioms atMostOne
end PairBound

