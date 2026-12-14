import CountsEight
namespace Eight
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 4000

/-- A witness that the frozen one-coordinate relaxation alone cannot prove the claim.
This makes no assertion that any demand set realizes these numbers. -/
def survives (a b c S : Int) :=
  let s := sq a + sq b + sq c
  0≤c ∧ c≤b ∧ b≤a ∧ a≤2104 ∧ a+b+c=2187 ∧ 2856496≤S ∧ S≤3188646 ∧
  s≤S ∧ S≤8*s ∧ S≤s + 729*(4374-2*(a-c))
/-- One feasible scalar witness even after the old two-center condition. -/
theorem relaxationOpen : survives 2015 86 86 2856496 ∧
    ¬ ((2187-2015:Int)+45 < 2*(99-16) ∧
         (16:Int)*4374+(129-16)<(129-99)*2187+(99-15)*(99-16)) := by
  unfold survives sq; decide

/-- Bound using two secants, independent of the empirical enumeration. -/
theorem quadratic (R d s : Int)
    (h : 2*s=R*R+3*(d*d)) (lo : -R≤3*d) (up : 3*d≤R)
    (top : R ≤ 2570+d) (bot : R ≤ 1458-d) (big : 2856496≤8*s) :
    s + 729*(4374-2*R) ≤ 2855000 := by
  have rs := Int.mul_nonneg (show 0≤R+3*d by omega) (show 0≤R-3*d by omega)
  have h1 : 3*s ≤ 2*(R*R) := by grind
  have minR : 720≤R := by
    by_cases small : R≤719
    · have v := Int.mul_nonneg (show 0≤719-R by omega) (show 0≤719+R by omega)
      grind
    · omega
  by_cases left : R ≤ 1927
  · have v := Int.mul_nonneg (show 0≤R-720 by omega) (show 0≤1927-R by omega)
    grind
  have v := Int.mul_nonneg (show 0≤2570-R+d by omega) (show 0≤2570-R-d by omega)
  have u := Int.mul_nonneg (show 0≤R-1928 by omega) (show 0≤2014-R by omega)
  grind

theorem sortedBound (a b c : Int) (ab : b≤a) (bc : c≤b) (ca : 0≤c)
    (cap : a≤2014) (total : a+b+c=2187) (big : 2856496≤8*(sq a+sq b+sq c)) :
    (sq a+sq b+sq c) + 729*(4374-2*(a-c)) ≤ 2855000 := by
  apply quadratic (a-c) (b-729) _ _ (by omega) (by omega) (by omega) (by omega) big
  have e : a=2187-b-c := by omega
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
end Eight

