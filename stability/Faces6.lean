import Rigidity
namespace Stability
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def face (i : Nat) (a : Fin 3) : Set6 := block i (fun t=>decide (t=a))

theorem faceAt (i : Nat) (hi : i<6) (a t : Fin 3) (y : T) (hy : y ∈ Y) :
    face i a (place i t y) = decide (t=a) := by
  simp [face,block,insertGet i t y (by rw [(wordMem _).mp hy];omega)]

theorem faceSum (i : Nat) (hi : i<6) (a : Fin 3) (f : T→Int) :
    sum (fun x=>ind (face i a x)*f x) X = sum (fun y=>f (place i a y)) Y := by
  unfold X; rw [sliceSum 5 i (by omega)]
  refine Eq.trans ?_ (BinaryWalsh.sumDelta _ (syUnique 3) a (syMem a) _)
  apply BinaryWalsh.sameSum; intro t _
  by_cases eq : t=a
  · subst t; simp only [ite_true]; apply BinaryWalsh.sameSum
    intro y hy; simp [faceAt i hi a a y hy,ind]
  · simp only [eq,ite_false]
    rw [BinaryWalsh.sameSum _ _ (fun _=>0) (fun y hy=>by simp [faceAt i hi a t y hy,eq,ind]),constMass,Int.mul_zero]

theorem faceSize6 (i : Nat) (hi : i<6) (a : Fin 3) : howMany X (face i a) = 243 := by
  have h := faceSum i hi a (fun _=>1)
  simp only [Int.mul_one,constMass] at h
  exact h

theorem faceHits (i : Nat) (hi : i<6) (a : Fin 3) (x : T) (hx : x ∈ X) :
    load 6 3 (face i a) x = if face i a x then 51 else 11 := by
  obtain ⟨t,z,hz,rfl⟩ := removePoint i (show i≤5 by omega) x hx
  have h := faceSum i hi a (entry 3 (place i t z))
  have step (y) : ind (decide (gap (place i t z) y<3) && face i a y) =
      ind (face i a y)*entry 3 (place i t z) y := by
    by_cases e : gap (place i t z) y < 3 <;> simp [e,ind,entry]
  unfold load howMany
  rw [BinaryWalsh.sameSum _ _ _ (fun y _=>step y),h,faceAt i hi a t z hz]
  have len := (wordMem _).mp hz
  by_cases eq : t=a
  · subst t
    rw [BinaryWalsh.sameSum _ _ (entry 3 z) (fun y hy=>by
      unfold entry;rw [insertDistance i a a z y (by omega) (len.trans ((wordMem _).mp hy).symm)]
      simp),rowMass _ _ z hz]
    simp only [decide_true,ite_true]; rfl
  · rw [BinaryWalsh.sameSum _ _ (entry 2 z) (fun y hy=>by
      unfold entry;rw [insertDistance i t a z y (by omega) (len.trans ((wordMem _).mp hy).symm)]
      simp [eq,show gap z y + 1 < 3 ↔ gap z y < 2 by omega]),rowMass _ _ z hz]
    simp only [eq,decide_false,Bool.false_eq_true,ite_false]; rfl

theorem hitsLower (A : Set6) (i : Nat) (hi : i<6) (a : Fin 3) (x : T) (hx : x ∈ X)
    (inside : face i a x = true) : count A i a ≤ load 6 3 A x + 192 := by
  let near := fun y=>decide (gap x y < 3)
  let F := face i a
  have step (y : T) :
      ind (F y)*ind (A y) + ind (near y && F y) ≤ ind (near y && A y) + ind (F y) := by
    cases near y <;> cases A y <;> cases F y <;> decide
  have e := sum_le X _ _ (fun y _=>step y)
  rw [sum_add,sum_add] at e
  change sum (fun y=>ind (face i a y)*ind (A y)) X + load 6 3 (face i a) x ≤
    load 6 3 A x + howMany X (face i a) at e
  rw [faceSum i hi a (fun y=>ind (A y)),faceHits i hi a x hx,inside,faceSize6 i hi a] at e
  change count A i a + 51 ≤ load 6 3 A x + 243 at e
  omega

theorem forceFace (A B : Set6) (sb : balancedSize 6 1 B) (cap : Cap A B)
    (i : Nat) (hi : i<6) (a : Fin 3) (heavyFace : 205 ≤ count A i a) :
    ∀ x ∈ X, B x = face i a x := by
  have sub (x) (hx : x ∈ X) : ind (face i a x) ≤ ind (B x) := by
    cases b : B x <;> cases e : face i a x <;> try decide
    have := hitsLower A i hi a x hx e
    have := cap x hx b
    omega
  have eq : howMany X (face i a) = howMany X B := (faceSize6 i hi a).trans (size B sb).symm
  intro x hx
  have v := BinaryWalsh.equalTerms X _ _ sub eq x hx
  cases e : B x <;> cases z : face i a x <;> simp_all [ind]
end Stability

