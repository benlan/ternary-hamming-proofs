import CountsNine
namespace Nine
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4000

/-- A witness that the frozen one-coordinate relaxation alone cannot prove the claim.
This makes no assertion that any demand set realizes these numbers. -/
def survives (a b c S : Int) :=
  let s := sq a + sq b + sq c
  0≤c ∧ c≤b ∧ b≤a ∧ a≤6450 ∧ a+b+c=6561 ∧ 26208718≤S ∧ S≤28697814 ∧
  s≤S ∧ S≤9*s ∧ S≤s + 2187*(13122-2*(a-c))
/-- Numerical survivors of all three frozen tests, with the number
of possible exemptions t included. No existence claim for actual sets. -/
def frozen (a b c S t : Int) :=
  let h := 6561-a
  survives a b c S ∧ 1≤t ∧ 112*h≤13122+145*t ∧
    ¬ (h+51<222 ∧ (18:Int)*13122+145<34*6561+112*111) ∧
    (264-h)*t ≤ 264

theorem relaxationOpen : frozen 6450 56 55 27259754 1 ∧ frozen 6142 210 209 26208718 234 := by
  unfold frozen survives sq; decide

/-- Bound using two secants, independent of the empirical enumeration. -/
theorem quadratic (R d s : Int)
    (h : 2*s=R*R+3*(d*d)) (lo : -R≤3*d) (up : 3*d≤R)
    (top : R ≤ 7908+d) (bot : R ≤ 4374-d) (big : 26208718≤9*s) :
    s + 2187*(13122-2*R) ≤ 26207000 := by
  have rs := Int.mul_nonneg (show 0≤R+3*d by omega) (show 0≤R-3*d by omega)
  have h1 : 3*s ≤ 2*(R*R) := by grind
  have minR : 2050≤R := by
    by_cases small : R≤2049
    · have v := Int.mul_nonneg (show 0≤2049-R by omega) (show 0≤2049+R by omega)
      grind
    · omega
  by_cases left : R ≤ 5931
  · have v := Int.mul_nonneg (show 0≤R-2050 by omega) (show 0≤5931-R by omega)
    grind
  have v := Int.mul_nonneg (show 0≤7908-R+d by omega) (show 0≤7908-R-d by omega)
  have u := Int.mul_nonneg (show 0≤R-5932 by omega) (show 0≤6141-R by omega)
  grind

theorem sortedBound (a b c : Int) (ab : b≤a) (bc : c≤b) (ca : 0≤c)
    (cap : a≤6141) (total : a+b+c=6561) (big : 26208718≤9*(sq a+sq b+sq c)) :
    (sq a+sq b+sq c) + 2187*(13122-2*(a-c)) ≤ 26207000 := by
  apply quadratic (a-c) (b-2187) _ _ (by omega) (by omega) (by omega) (by omega) big
  have e : a=6561-b-c := by omega
  rw [e]; unfold sq; grind

/-- A sorted ordering, carrying a proof that it sums every function correctly. -/
def Ordering3 (a b c : Fin 3) := ∀ f : Fin 3→Int, sum f (sy 3)=f a+f b+f c
theorem sort3 (f : Fin 3→Int) : ∃ a b c, Ordering3 a b c ∧ f b≤f a ∧ f c≤f b := by
  have order (x y z : Int) : (y≤x ∧ z≤y) ∨ (z≤x ∧ y≤z) ∨ (x≤y ∧ z≤x) ∨
      (z≤y ∧ x≤z) ∨ (x≤z ∧ y≤x) ∨ (y≤z ∧ x≤y) := by omega
  have e (g : Fin 3→Int) : sum g (sy 3)=g 0+(g 1+(g 2+0)) := rfl
  rcases order (f 0) (f 1) (f 2) with h|h|h|h|h|h
  · exact ⟨0,1,2,fun g=>by rw [e];omega,h⟩
  · exact ⟨0,2,1,fun g=>by rw [e];omega,h⟩
  · exact ⟨1,0,2,fun g=>by rw [e];omega,h⟩
  · exact ⟨1,2,0,fun g=>by rw [e];omega,h⟩
  · exact ⟨2,0,1,fun g=>by rw [e];omega,h⟩
  · exact ⟨2,1,0,fun g=>by rw [e];omega,h⟩
end Nine

