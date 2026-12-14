import InsideFaceEight
namespace Eight
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 4000
open PairBound

theorem holesCount (A : Set8) (i : Nat) (hi : i<8) (a : Fin 3) :
    holes 8 (face i a) A + count A i a = 2187 := by
  have point (x) : ind (face i a x && !(A x)) + ind (face i a x)*ind (A x) = ind (face i a x) := by
    cases face i a x <;> cases A x <;> decide
  have h := BinaryWalsh.sameSum X _ _ (fun x _=>point x)
  rw [sum_add,faceSum i hi a (fun x=>ind (A x))] at h
  exact h.trans (faceSize8 i hi a)

/-- Counting ordered pairs closes the remaining interval independently
of any individual marginal counts. -/
theorem upperExceptions (t h : Int) (small : h≤172)
    (pairs : 176*t*(t-1) ≤ h*t*t) : t≤44 := by
  by_cases pos : 44<t
  · have p := Int.mul_pos (show 0<t by omega) (show 0<4*t-176 by omega)
    have b := Int.mul_nonneg (show 0≤172-h by omega) (BinaryWalsh.sq_nonneg t)
    grind
  · omega

theorem lowerExceptions (t h : Int) (large : 121≤h)
    (cost : 84*h ≤ 4374+113*t) : 52≤t := by omega

theorem excludesSurvivors (t h : Int) (small : h≤172)
    (cost : 84*h ≤ 4374+113*t)
    (pairs : 176*t*(t-1) ≤ h*t*t) : h<121 := by
  by_cases large : 121≤h
  · have := upperExceptions t h small pairs
    have := lowerExceptions t h large cost
    omega
  · omega

/-- The new geometric step takes only the 2015 lower bound from the frozen
method. It applies without assuming the other seven marginal triples. -/
theorem upgrade (A B : Set8) (sa : balancedSize 8 1 A) (sb : balancedSize 8 1 B)
    (cap : Cap A B) (i : Nat) (hi : i<8) (a : Fin 3) (large : 2015 ≤ count A i a) :
    (∀x∈X, B x=face i a x) ∧ 2135 ≤ count A i a := by
  have sf := faceSize8 i hi a
  have fbal : balancedSize 8 1 (face i a) := by
    change 3*howMany X (face i a) = 1*6561;rw [sf];decide
  have out : howMany X (fun x=> !(face i a x))=4374 := by
    have e := outsideCount 8 1 (face i a) fbal
    change 3*howMany X (fun x=> !(face i a x))=(3-1)*6561 at e;omega
  have holesEq := holesCount A i hi a
  have cost := PairBound.budget (n:=8) (k:=3) (face i a) A B 99 15 16
    (sf.trans (size A sa).symm) (sf.trans (size B sb).symm)
    (faceHits i hi a) cap
  rw [sf,out] at cost
  change (129-99)*2187+(99-15)*holes 8 (face i a) A ≤
    16*4374+(129-16)*holes 8 (face i a) B at cost
  have bound := excludesSurvivors (holes 8 (face i a) B) (holes 8 (face i a) A)
    (by omega) (by omega) (countPairs A B cap i hi a)
  have pair : holes 8 (face i a) A + (3:Int)*V 3 7 2 < 2*(99-16) := by
    change holes 8 (face i a) A + 3*15 < 2*(99-16);omega
  have gap : 16*howMany X (fun x=> !(face i a x)) + (V 3 8 3-16) <
      (V 3 8 3-99)*howMany X (face i a) + (99-15)*(99-16) := by
    rw [sf,out];decide
  obtain ⟨eq,h⟩ := PairBound.rigidity (n:=7) (r:=2) (face i a) A B 99 15 16
    (sf.trans (size A sa).symm) (sf.trans (size B sb).symm)
    (faceHits i hi a) cap (by decide) (by decide) pair gap
  rw [sf,out] at h
  change (129-99)*2187+(99-15)*holes 8 (face i a) A ≤ 16*4374 at h
  exact ⟨eq,by omega⟩

/-- Two independent sets A and B, each of size 2187 in the ternary eight-cube.
If every center outside B sees at most 16 demands within distance two,
then B is a coordinate face and at most 52 demands are outside that face.
Here load uses an exclusive distance threshold. -/
theorem stabilityEight (A B : W 3→Bool)
    (sa : balancedSize 8 1 A) (sb : balancedSize 8 1 B)
    (cap : ∀x∈cube 3 8, B x=false → load 8 3 A x ≤ 16) :
    ∃i, i<8 ∧ ∃a : Fin 3, (∀x∈cube 3 8,B x=true ↔ x[i]?=some a) ∧
      2135 ≤ howMany (cube 3 8) (fun x=>A x && B x) := by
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
#print axioms stabilityEight
end Eight

