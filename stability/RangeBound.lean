import Counts
namespace Stability
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

/-- The sharp upper bound for the *relaxed* one-coordinate test.
No enumeration of count triples is required. -/
theorem quadratic (R d s : Int)
    (h : 2*s=R*R+3*(d*d)) (lo : -R≤3*d) (up : 3*d≤R)
    (top : R ≤ 246+d) (bot : R ≤ 162-d) (big : 32600≤6*s) :
    s + 81*(486-2*R) ≤ 32090 := by
  have rs := Int.mul_nonneg (show 0≤R+3*d by omega) (show 0≤R-3*d by omega)
  have h1 : 3*s ≤ 2*(R*R) := by grind
  have minR : 91≤R := by
    by_cases small : R≤90
    · have v := Int.mul_nonneg (show 0≤90-R by omega) (show 0≤90+R by omega)
      grind
    · omega
  by_cases left : R ≤ 183
  · have v := Int.mul_nonneg (show 0≤R-91 by omega) (show 0≤183-R by omega)
    grind
  by_cases mid : R=184
  · subst R
    have v := Int.mul_nonneg (show 0≤61-d by omega) (show 0≤61+d by omega)
    grind
  have v := Int.mul_nonneg (show 0≤246-R+d by omega) (show 0≤246-R-d by omega)
  have u := Int.mul_nonneg (show 0≤R-185 by omega) (show 0≤204-R by omega)
  grind

theorem sortedBound (a b c : Int) (ab : b≤a) (bc : c≤b) (ca : 0≤c)
    (cap : a≤204) (total : a+b+c=243) (big : 32600≤6*(sq a+sq b+sq c)) :
    (sq a+sq b+sq c) + 81*(486-2*(a-c)) ≤ 32090 := by
  apply quadratic (a-c) (b-81) _ _ (by omega) (by omega) (by omega) (by omega) big
  have e : a=243-b-c := by omega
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
end Stability

