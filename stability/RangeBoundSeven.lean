import CountsSeven
namespace Seven
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 4000

/-- A witness that the frozen one-coordinate relaxation alone cannot prove the claim.
This makes no assertion that any demand set realizes these numbers. -/
def survives (a b c S : Int) :=
  let s := sq a + sq b + sq c
  0≤c ∧ c≤b ∧ b≤a ∧ a≤670 ∧ a+b+c=729 ∧ 308236≤S ∧ S≤354294 ∧
  s≤S ∧ S≤7*s ∧ S≤s + 243*(1458-2*(a-c))
theorem relaxationOpen : survives 670 30 29 308236 := by
  unfold survives sq; decide

/-- Bound using two secants, independent of the empirical enumeration. -/
theorem quadratic (R d s : Int)
    (h : 2*s=R*R+3*(d*d)) (lo : -R≤3*d) (up : 3*d≤R)
    (top : R ≤ 822+d) (bot : R ≤ 486-d) (big : 308236≤7*s) :
    s + 243*(1458-2*R) ≤ 308000 := by
  have rs := Int.mul_nonneg (show 0≤R+3*d by omega) (show 0≤R-3*d by omega)
  have h1 : 3*s ≤ 2*(R*R) := by grind
  have minR : 250≤R := by
    by_cases small : R≤249
    · have v := Int.mul_nonneg (show 0≤249-R by omega) (show 0≤249+R by omega)
      grind
    · omega
  by_cases left : R ≤ 616
  · have v := Int.mul_nonneg (show 0≤R-250 by omega) (show 0≤616-R by omega)
    grind
  have v := Int.mul_nonneg (show 0≤822-R+d by omega) (show 0≤822-R-d by omega)
  have u := Int.mul_nonneg (show 0≤R-617 by omega) (show 0≤654-R by omega)
  grind

theorem sortedBound (a b c : Int) (ab : b≤a) (bc : c≤b) (ca : 0≤c)
    (cap : a≤654) (total : a+b+c=729) (big : 308236≤7*(sq a+sq b+sq c)) :
    (sq a+sq b+sq c) + 243*(1458-2*(a-c)) ≤ 308000 := by
  apply quadratic (a-c) (b-243) _ _ (by omega) (by omega) (by omega) (by omega) big
  have e : a=729-b-c := by omega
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
end Seven

