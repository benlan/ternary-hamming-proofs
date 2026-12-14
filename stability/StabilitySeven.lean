import PairPrinciple
import FacesSeven
namespace Seven
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 4000
open PairBound

theorem holesCount (A : Set7) (i : Nat) (hi : i<7) (a : Fin 3) :
    holes 7 (face i a) A + count A i a = 729 := by
  have point (x) : ind (face i a x && !(A x)) + ind (face i a x)*ind (A x) = ind (face i a x) := by
    cases face i a x <;> cases A x <;> decide
  have h := BinaryWalsh.sameSum X _ _ (fun x _=>point x)
  rw [sum_add,faceSum i hi a (fun x=>ind (A x))] at h
  exact h.trans (faceSize7 i hi a)

/-- The new geometric step takes only the 655 lower bound from the frozen
method. It applies without assuming the other six marginal triples. -/
theorem upgrade (A B : Set7) (sa : balancedSize 7 1 A) (sb : balancedSize 7 1 B)
    (cap : Cap A B) (i : Nat) (hi : i<7) (a : Fin 3) (large : 655 ≤ count A i a) :
    (∀x∈X, B x=face i a x) ∧ 705 ≤ count A i a := by
  have sf := faceSize7 i hi a
  have fbal : balancedSize 7 1 (face i a) := by
    change 3*howMany X (face i a) = 1*2187;rw [sf];decide
  have out : howMany X (fun x=> !(face i a x))=1458 := by
    have e := outsideCount 7 1 (face i a) fbal
    change 3*howMany X (fun x=> !(face i a x))=(3-1)*2187 at e;omega
  have holesEq := holesCount A i hi a
  have pair : holes 7 (face i a) A + (3:Int)*V 3 6 2 < 2*(73-14) := by
    change holes 7 (face i a) A + 3*13 < 2*(73-14);omega
  have gap : 14*howMany X (fun x=> !(face i a x)) + (V 3 7 3-14) <
      (V 3 7 3-73)*howMany X (face i a) + (73-13)*(73-14) := by
    rw [sf,out];decide
  obtain ⟨eq,h⟩ := PairBound.rigidity (n:=6) (r:=2) (face i a) A B 73 13 14
    (sf.trans (size A sa).symm) (sf.trans (size B sb).symm)
    (faceHits i hi a) cap (by decide) (by decide) pair gap
  rw [sf,out] at h
  change (99-73)*729+(73-13)*holes 7 (face i a) A ≤ 14*1458 at h
  exact ⟨eq,by omega⟩

/-- Two independent sets A and B, each of size 729 in the ternary seven-cube.
If every center outside B sees at most 14 demands within distance two,
then B is a coordinate face and at most 24 demands are outside that face.
Here load uses an exclusive distance threshold. -/
theorem stabilitySeven (A B : W 3→Bool)
    (sa : balancedSize 7 1 A) (sb : balancedSize 7 1 B)
    (cap : ∀x∈cube 3 7, B x=false → load 7 3 A x ≤ 14) :
    ∃i, i<7 ∧ ∃a : Fin 3, (∀x∈cube 3 7,B x=true ↔ x[i]?=some a) ∧
      705 ≤ howMany (cube 3 7) (fun x=>A x && B x) := by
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
#print axioms stabilitySeven
end Seven

