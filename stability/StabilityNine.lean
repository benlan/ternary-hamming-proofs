import SharedHoles
import WeightedBudget
namespace Nine
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4000
open PairBound

theorem holesCount (A : Set9) (i : Nat) (hi : i<9) (a : Fin 3) :
    holes 9 (face i a) A + count A i a = 6561 := by
  have point (x) : ind (face i a x && !(A x)) + ind (face i a x)*ind (A x) = ind (face i a x) := by
    cases face i a x <;> cases A x <;> decide
  have h := BinaryWalsh.sameSum X _ _ (fun x _=>point x)
  rw [sum_add,faceSum i hi a (fun x=>ind (A x))] at h
  exact h.trans (faceSize9 i hi a)

/-- The third frozen test leaves only the two observed ranges. -/
theorem frozenSplit (h t : Int) (pos : 0<t) (cost : 112*h ≤ 13122+145*t)
    (pairs : 264*t*(t-1) ≤ h*t*t) :
    (h≤118 ∧ t=1) ∨ 262≤h := by
  have cut : (264-h)*t ≤ 264 := by
    have q : t*((264-h)*t) ≤ t*264 := by grind
    exact Int.le_of_mul_le_mul_left q pos
  by_cases lo : h≤119
  · have p := Int.mul_nonneg (show 0≤119-h by omega) (Int.le_of_lt pos)
    have one : t≤1 := by grind
    left;omega
  by_cases hi : 262≤h
  · exact Or.inr hi
  have p := Int.mul_nonneg (show 0≤h-120 by omega) (show 0≤261-h by omega)
  have q := Int.mul_le_mul_of_nonneg_left cost (show 0≤264-h by omega)
  grind

theorem upgrade (A B : Set9) (sa : balancedSize 9 1 A) (sb : balancedSize 9 1 B)
    (cap : Cap A B) (i : Nat) (hi : i<9) (a : Fin 3) (large : 6142 ≤ count A i a) :
    (∀x∈X, B x=face i a x) ∧ 6444 ≤ count A i a := by
  have sf := faceSize9 i hi a
  have fbal : balancedSize 9 1 (face i a) := by
    change 3*howMany X (face i a) = 1*19683;rw [sf];decide
  have out : howMany X (fun x=> !(face i a x))=13122 := by
    have e := outsideCount 9 1 (face i a) fbal
    change 3*howMany X (fun x=> !(face i a x))=(3-1)*19683 at e;omega
  have holesEq := holesCount A i hi a
  have cost := PairBound.budget (n:=9) (k:=3) (face i a) A B 129 17 18
    (sf.trans (size A sa).symm) (sf.trans (size B sb).symm)
    (faceHits i hi a) cap
  rw [sf,out] at cost
  change (163-129)*6561+(129-17)*holes 9 (face i a) A ≤
    18*13122+(163-18)*holes 9 (face i a) B at cost
  have budget9 : 112*holes 9 (face i a) A ≤ 13122+145*holes 9 (face i a) B := by omega
  have sub (x) (hx : x∈X) : ind (face i a x) ≤ ind (B x) := by
    cases fx:face i a x <;> cases bx:B x <;> try decide
    have six := needSix A B sa sb cap i hi a x hx fx bx
    have pos : 0<holes 9 (face i a) B := by omega
    have split := frozenSplit _ _ pos budget9 (countPairs A B cap i hi a)
    have small := noLarge _ _ (by show holes 9 (face i a) A ≤ 419;omega) budget9
      (secondMoment A B cap i hi a pos)
    omega
  have eq (x) (hx : x∈X) : B x=face i a x := by
    have v := BinaryWalsh.equalTerms X _ _ sub (sf.trans (size B sb).symm) x hx
    cases fx:face i a x <;> cases bx:B x <;> simp [fx,bx,ind] at v ⊢
  have zero : holes 9 (face i a) B=0 := by
    have e (x) (hx : x∈X) : ind (face i a x && !(B x)) = 0 := by
      rw [eq x hx];cases face i a x <;> decide
    unfold holes howMany;rw [BinaryWalsh.sameSum _ _ _ e,constMass,Int.mul_zero]
  exact ⟨eq,by omega⟩

/-- Two independent sets A and B, each of size 6561 in the ternary nine-cube.
If every center outside B sees at most 18 demands within distance two,
then B is a coordinate face and at most 117 demands are outside that face.
Here load uses an exclusive distance threshold. -/
theorem stabilityNine (A B : W 3→Bool)
    (sa : balancedSize 9 1 A) (sb : balancedSize 9 1 B)
    (cap : ∀x∈cube 3 9, B x=false → load 9 3 A x ≤ 18) :
    ∃i, i<9 ∧ ∃a : Fin 3, (∀x∈cube 3 9,B x=true ↔ x[i]?=some a) ∧
      6444 ≤ howMany (cube 3 9) (fun x=>A x && B x) := by
  obtain ⟨i,hi,a,large⟩ := heavyOfCap A B sa sb cap
  obtain ⟨eq,h⟩ := upgrade A B sa sb cap i hi a large
  refine ⟨i,hi,a,?_,?_⟩
  · intro x hx; rw [eq x hx]
    unfold face block;cases x[i]? <;> simp
  · have both (x) (hx : x∈X) : ind (A x && B x) = ind (face i a x) * ind (A x) := by
      rw [eq x hx];cases A x <;> cases face i a x <;> decide
    unfold howMany;rw [BinaryWalsh.sameSum _ _ _ both,faceSum i hi a (fun x=>ind (A x))]
    exact h

#print axioms relaxationOpen
#print axioms heavyOfCap
#print axioms upgrade
#print axioms stabilityNine
end Nine

